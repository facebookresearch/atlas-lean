/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.InfiniteDihedralPresentation

/-- The presented group `⟨a, b ∣ a², abab⟩` is not finite. -/
example : ¬ Finite (PresentedGroup ({FreeGroup.of 0 ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1} :
      Set (FreeGroup (Fin 2)))) :=
  have := DihedralGroup.infinite_presentedGroup_dihedral
  not_finite_iff_infinite.mpr this

/-- In particular it has no `Fintype` structure of any cardinality. -/
example (n : ℕ) : ¬ Nat.card (PresentedGroup ({FreeGroup.of 0 ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1} :
      Set (FreeGroup (Fin 2)))) = n + 1 := by
  have := DihedralGroup.infinite_presentedGroup_dihedral
  simp [Nat.card_eq_zero_of_infinite]
