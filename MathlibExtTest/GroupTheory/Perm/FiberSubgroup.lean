/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Perm.DomMulAct
import MathlibExt.GroupTheory.Perm.FiberSubgroup

/-! # Tests for the subgroup of permutations preserving the fibers of a function -/

-- The identity preserves every fiber.
example {A C : Type*} (f : A → C) : (1 : Equiv.Perm A) ∈ Equiv.Perm.fiberSubgroup f :=
  one_mem _

-- On `Fin 3`, `fun i ↦ i.val / 2` has the fibers `{0, 1}` and `{2}`: swapping `0` and `1`
-- preserves them.
example : Equiv.swap (0 : Fin 3) 1 ∈ Equiv.Perm.fiberSubgroup (fun i : Fin 3 ↦ i.val / 2) := by
  rw [Equiv.Perm.mem_fiberSubgroup]
  decide

-- Swapping `1` and `2`, which lie in different fibers, does not.
example : Equiv.swap (1 : Fin 3) 2 ∉ Equiv.Perm.fiberSubgroup (fun i : Fin 3 ↦ i.val / 2) := by
  rw [Equiv.Perm.mem_fiberSubgroup]
  decide

-- Membership is stabilization of `f` under Mathlib's domain action of `Equiv.Perm A`.
example {A C : Type*} (f : A → C) (g : Equiv.Perm A) :
    g ∈ Equiv.Perm.fiberSubgroup f ↔
      DomMulAct.mk g ∈ MulAction.stabilizer (Equiv.Perm A)ᵈᵐᵃ f := by
  rw [DomMulAct.mem_stabilizer_iff, Equiv.Perm.mem_fiberSubgroup]
  simp [funext_iff]
