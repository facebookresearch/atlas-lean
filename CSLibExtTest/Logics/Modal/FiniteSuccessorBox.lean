/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.FiniteSuccessorBox

namespace Cslib.Modal.KripkeModel

private def countdown : KripkeModel ℕ Unit :=
  ⟨⟨0⟩, fun x y ↦ y + 1 = x, fun _ _ ↦ False⟩

private theorem countdown_finite (x : ℕ) : ({y | countdown.rel x y} : Set ℕ).Finite := by
  apply (Set.finite_singleton (x - 1)).subset
  intro y hy
  change y + 1 = x at hy
  exact Set.mem_singleton_iff.mpr (by omega)

-- The ambient model is infinite, and the one-step predecessors reach 2 in three stages.
example : (2 : ℕ) ∈ (countdown.goalBoxStep {0}).lfp := by
  rw [countdown.goalBoxStep_lfp_eq_iUnion_iterate {0} countdown_finite]
  refine Set.mem_iUnion.mpr ⟨3, ?_⟩
  apply Or.inr
  intro y hy
  have same : y = 1 := by change y + 1 = 2 at hy; omega
  subst y
  apply Or.inr
  intro y hy
  have same : y = 0 := by change y + 1 = 1 at hy; omega
  subst y
  exact Or.inl (Set.mem_singleton 0)

private def fan : KripkeModel ℕ Unit := ⟨⟨0⟩, fun _ _ ↦ True, fun _ _ ↦ False⟩
private def stage (n : ℕ) : Set ℕ := {x | x < n}

-- The box can hold at an increasing union but at no individual stage.
example : (0 : ℕ) ∈ fan.successorBox (⋃ n, stage n) ∧
    ¬ ∃ n, (0 : ℕ) ∈ fan.successorBox (stage n) := by
  refine ⟨fun y _ ↦ Set.mem_iUnion.mpr ⟨y + 1, Nat.lt_succ_self y⟩, ?_⟩
  rintro ⟨n, h⟩
  exact (Nat.lt_irrefl n) (h n trivial)

end Cslib.Modal.KripkeModel
