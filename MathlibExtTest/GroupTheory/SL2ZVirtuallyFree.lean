/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SL2ZVirtuallyFree

/-!
# Tests for `SL(2, ℤ)` being virtually free

The statement yields a free subgroup of rank two and index `12`. The matrix `-1` lies in the
level-two subgroup but not in the free subgroup, which separates the two subgroups.
-/

open scoped MatrixGroups

namespace MathlibExtTest.GroupTheory.SL2ZVirtuallyFree

open MathlibExt.GroupTheory.SL2ZVirtuallyFreeWanted

example : ∃ F : Subgroup SL(2, ℤ), F.index = 12 ∧ Nonempty (FreeGroupBasis (Fin 2) F) := by
  obtain ⟨F', -, -, -, -, -, -, hF', -, hfree⟩ := sl2ZVirtuallyFree_holds
  exact ⟨F', hF', hfree⟩

example : ∃ F' G : Subgroup SL(2, ℤ), F' < G ∧ F'.relIndex G = 2 := by
  obtain ⟨F', G, hF', hG, hle, hrel, -⟩ := sl2ZVirtuallyFree_holds
  let a : SL(2, ℤ) := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two_of]⟩
  have haG : a ∈ G := (hG a).2 ⟨-1, -1, 0, 0, by simp [a], by simp [a], by simp [a], by simp [a]⟩
  have haF' : a ∉ F' := by
    rw [hF' a]
    rintro ⟨m, -, -, -, h, -, -, -⟩
    simp only [a, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one] at h
    omega
  exact ⟨F', G, lt_of_le_of_ne hle fun h => haF' (h ▸ haG), hrel⟩

end MathlibExtTest.GroupTheory.SL2ZVirtuallyFree
