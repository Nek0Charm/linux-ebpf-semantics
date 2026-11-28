From compcert Require Import Values Memory.
From bpf.semantics Require Import ebpfState ebpfArrayMap.

Inductive bpf_map := ArrayMap (layout: array_map).

Record map_conditions := {
  map_pre: regset -> mem -> bool;
  map_post: regset -> mem -> val -> mem -> bool;
  map_write_allowed: regset -> mem -> val -> memory_snapshot -> bool
}.

Definition map_conditions_for (op: map_operation) (map: bpf_map) : map_conditions :=
  match map with
  | ArrayMap layout =>
      {| map_pre := array_pre op;
         map_post := array_post op layout;
         map_write_allowed := array_write_allowed op layout |}
  end.
