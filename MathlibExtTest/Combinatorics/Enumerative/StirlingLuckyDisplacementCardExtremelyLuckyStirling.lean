/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacementCardExtremelyLuckyStirling

/-!
# Tests for counting extremely lucky Stirling permutations

The count is two at order two and five at order three. Concrete words exercise the
characterization by decreasing second occurrences in both directions.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementCardExtremelyLuckyStirling

open MetaMathlibExt

example : Nat.card {w : Fin 4 → ℕ //
    IsStirlingPermutation 2 w ∧ (stirlingLuckySet (n := 2) w).card = 2} = 2 := by
  exact (card_extremely_lucky_stirling 2 (by decide)).trans catalan_two

example : Nat.card {w : Fin 6 → ℕ //
    IsStirlingPermutation 3 w ∧ (stirlingLuckySet (n := 3) w).card = 3} = 5 := by
  exact (card_extremely_lucky_stirling 3 (by decide)).trans catalan_three

example : (stirlingLuckySet (n := 2) ![1, 2, 2, 1]).card = 2 := by
  have hw : IsStirlingPermutation 2 ![1, 2, 2, 1] := by decide
  exact (stirlingLuckySet_card_eq_iff 2 _ hw).mpr (by decide)

example : (stirlingLuckySet (n := 2) ![1, 1, 2, 2]).card ≠ 2 := by
  have hw : IsStirlingPermutation 2 ![1, 1, 2, 2] := by decide
  intro h
  have hd := (stirlingLuckySet_card_eq_iff 2 _ hw).mp h
  have := hd 1 3 ⟨0, by decide, by decide⟩ ⟨2, by decide, by decide⟩ (by decide)
  norm_num at this

example : (stirlingLuckySet (n := 3) ![3, 3, 1, 2, 2, 1]).card = 3 := by
  have hw : IsStirlingPermutation 3 ![3, 3, 1, 2, 2, 1] := by decide
  exact (stirlingLuckySet_card_eq_iff 3 _ hw).mpr (by decide)

end MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementCardExtremelyLuckyStirling
