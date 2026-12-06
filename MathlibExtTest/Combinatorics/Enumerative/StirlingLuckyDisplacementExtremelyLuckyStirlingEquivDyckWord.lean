/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacementExtremelyLuckyStirlingEquivDyckWord

/-!
# Tests for extremely lucky Stirling permutations and Dyck words

The nested and concatenated words of order two are extremely lucky, while `1122` is not.
The bijection gives five extremely lucky Stirling permutations of order three.

## References

* L. Colmenarejo et al., *On the Lucky and Displacement Statistics of Stirling Permutations*,
  Journal of Integer Sequences 27 (2024), Article 24.6.7, Theorem 18.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementExtremelyLuckyStirlingEquivDyckWord

open MetaMathlibExt

example : let w : Fin 4 → ℕ := ![1, 2, 2, 1]
    IsStirlingPermutation 2 w ∧ (stirlingLuckySet (n := 2) w).card = 2 := by
  dsimp only
  have hw : IsStirlingPermutation 2 ![1, 2, 2, 1] := by decide +kernel
  exact ⟨hw, (stirlingLuckySet_card_eq_iff 2 _ hw).mpr (by decide +kernel)⟩

example : let w : Fin 4 → ℕ := ![2, 2, 1, 1]
    IsStirlingPermutation 2 w ∧ (stirlingLuckySet (n := 2) w).card = 2 := by
  dsimp only
  have hw : IsStirlingPermutation 2 ![2, 2, 1, 1] := by decide +kernel
  exact ⟨hw, (stirlingLuckySet_card_eq_iff 2 _ hw).mpr (by decide +kernel)⟩

example : let w : Fin 4 → ℕ := ![1, 1, 2, 2]
    IsStirlingPermutation 2 w ∧ (stirlingLuckySet (n := 2) w).card ≠ 2 := by
  dsimp only
  have hw : IsStirlingPermutation 2 ![1, 1, 2, 2] := by decide +kernel
  refine ⟨hw, ?_⟩
  intro hl
  have h := (stirlingLuckySet_card_eq_iff 2 _ hw).mp hl 1 3
    ⟨0, by decide, rfl⟩ ⟨2, by decide, rfl⟩ (by decide)
  exact (by decide : ¬ (2 < (1 : ℕ))) h

example : Nat.card {w : Fin (2 * 3) → ℕ //
    IsStirlingPermutation 3 w ∧ (stirlingLuckySet w).card = 3} = 5 := by
  obtain ⟨e⟩ := extremely_lucky_stirling_equiv_dyckWord 3
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  exact catalan_three

end MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementExtremelyLuckyStirlingEquivDyckWord
