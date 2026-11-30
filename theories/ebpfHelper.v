From Coq Require Import ZArith List.
From compcert Require Import Integers Values Memory.
From bpf.semantics Require Import ebpfSyntax ebpfState ebpfMap.

Import ListNotations.
Open Scope Z_scope.

Inductive helper_postcondition :=
  | NoMemoryEffect (returns: val -> bool)
  | MemoryPost (holds: regset -> mem -> val -> mem -> bool)
               (may_write: option (regset -> mem -> val -> memory_snapshot -> bool)).

Record helper_spec := {
  helper_id: Z;
  (* None denotes an unconditional precondition. *)
  helper_pre: option (regset -> mem -> bool);
  helper_post: helper_postcondition
}.

Definition helper_pre_holds (spec: helper_spec) (rs: regset) (m: mem) : bool :=
  match helper_pre spec with
  | None => true
  | Some pre => pre rs m
  end.

(** Check the supplied changes and return the permitted post-state. *)
Definition helper_post_holds (spec: helper_spec) (rs: regset)
    (m: mem) (result: val) (changes: list memory_snapshot) : option mem :=
  match helper_post spec with
  | NoMemoryEffect returns =>
      match changes with
      | [] => if returns result then Some m else None
      | _ :: _ => None
      end
  | MemoryPost holds may_write =>
      match overlay_snapshots m changes with
      | None => None
      | Some m' =>
          let allowed := match may_write with
                         | None => true
                         | Some check => forallb (check rs m result) changes
                         end in
          if (allowed && holds rs m result m')%bool then Some m' else None
      end
  end.

Definition bpf_get_prandom_u32: helper_spec := {|
  helper_id := 7;
  helper_pre := None;
  helper_post := NoMemoryEffect (fun result =>
    match result with
    | Vlong n => Z.ltb (Int64.unsigned n) (2 ^ 32)
    | _ => false
    end)
|}.

Definition map_helper_id (op: map_operation) : Z :=
  match op with MapLookup => 1 | MapUpdate => 2 | MapDelete => 3 end.

Definition bpf_map_lookup_elem (map: bpf_map) : helper_spec :=
  let c := map_conditions_for MapLookup map in
  {| helper_id := map_helper_id MapLookup;
     helper_pre := Some (map_pre c);
     helper_post := MemoryPost (map_post c) (Some (map_write_allowed c)) |}.

Definition bpf_map_update_elem (map: bpf_map) : helper_spec :=
  let c := map_conditions_for MapUpdate map in
  {| helper_id := map_helper_id MapUpdate;
     helper_pre := Some (map_pre c);
     helper_post := MemoryPost (map_post c) (Some (map_write_allowed c)) |}.

Definition bpf_map_delete_elem (map: bpf_map) : helper_spec :=
  let c := map_conditions_for MapDelete map in
  {| helper_id := map_helper_id MapDelete;
     helper_pre := Some (map_pre c);
     helper_post := MemoryPost (map_post c) (Some (map_write_allowed c)) |}.

Definition find_map_operation (id: Z) : option map_operation :=
  List.find (fun op => Z.eqb id (map_helper_id op)) [MapLookup; MapUpdate; MapDelete].

Definition map_helper_spec (op: map_operation) : bpf_map -> helper_spec :=
  match op with
  | MapLookup => bpf_map_lookup_elem
  | MapUpdate => bpf_map_update_elem
  | MapDelete => bpf_map_delete_elem
  end.

Definition find_helper (id: Z) (map: option bpf_map) : option helper_spec :=
  match find_map_operation id with
  | Some op => option_map (map_helper_spec op) map
  | None => if id =? helper_id bpf_get_prandom_u32 then Some bpf_get_prandom_u32 else None
  end.
