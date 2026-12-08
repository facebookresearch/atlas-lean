/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberFive

/-! # Tests for modular Schur numbers modulo 5 -/

open MetaMathlibExt

private theorem schur_eq_iff {k l n : ℕ} (hk : 0 < k) :
    modularSchurNumber 5 k l = n ↔
      HasSumFreePartitionMod 5 k l n ∧ ¬HasSumFreePartitionMod 5 k l (n + 1) := by
  rw [← le_modularSchurNumber_iff (by decide) hk, ← le_modularSchurNumber_iff (by decide) hk]
  omega

-- Compute attainability at both sides of each cutoff by enumerating finite colorings,
-- without using the formula under test or its chosen witnesses.
example : modularSchurNumber 5 2 6 = 0 := by
  rw [schur_eq_iff (by decide), hasSumFreePartitionMod_iff_exists_fin_coloring (by decide),
    hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)]
  decide

example : modularSchurNumber 5 1 2 = 1 := by
  rw [schur_eq_iff (by decide), hasSumFreePartitionMod_iff_exists_fin_coloring (by decide),
    hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)]
  decide

example : modularSchurNumber 5 2 3 = 2 := by
  rw [schur_eq_iff (by decide), hasSumFreePartitionMod_iff_exists_fin_coloring (by decide),
    hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)]
  decide

-- The third singleton color makes length three attainable at arity three.
example : 3 ≤ modularSchurNumber 5 3 3 := by
  apply (le_modularSchurNumber_iff (by decide) (by decide)).mpr
  apply (hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)).mpr
  exact ⟨id, by decide⟩

example : modularSchurNumber 5 2 2 = 4 := by
  rw [schur_eq_iff (by decide), hasSumFreePartitionMod_iff_exists_fin_coloring (by decide),
    hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)]
  decide

-- A different three-color certificate groups 2 with 3 and separates 1 and 4.
example : 4 ≤ modularSchurNumber 5 3 2 := by
  apply (le_modularSchurNumber_iff (by decide) (by decide)).mpr
  apply (hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)).mpr
  exact ⟨![0, 1, 1, 2], by decide⟩

example : modularSchurNumber 5 2 4 = 2 := by
  rw [schur_eq_iff (by decide), hasSumFreePartitionMod_iff_exists_fin_coloring (by decide),
    hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)]
  decide

-- Four singleton classes avoid all monochromatic triples: 3a is not congruent to a
-- for a = 1, 2, 3, 4. This reaches the cutoff even at arity three.
example : 4 ≤ modularSchurNumber 5 4 3 := by
  apply (le_modularSchurNumber_iff (by decide) (by decide)).mpr
  apply (hasSumFreePartitionMod_iff_exists_fin_coloring (by decide)).mpr
  exact ⟨id, by decide⟩

-- Client: the exceptional arity-two value already holds with only two colors.
example : modularSchurNumber 5 2 2 = 4 :=
  ((modularSchurNumber_five 2 2 (by decide) (by decide)).2 (by decide)).2.2
    (Or.inl ⟨Or.inl rfl, rfl⟩)
