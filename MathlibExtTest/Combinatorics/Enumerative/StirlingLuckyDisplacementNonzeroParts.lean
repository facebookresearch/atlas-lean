/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacementNonzeroParts

/-!
# Tests for Stirling permutations with `n` nonzero displacements

The count is one at order zero, two at order two and five at order three. Concrete words show
that the extremely lucky word `1221` has two nonzero displacements while `1122` has three.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementNonzeroParts

open MetaMathlibExt

example : Nat.card {w : Fin (2 * 0) → ℕ // IsStirlingPermutation 0 w ∧
    (Finset.univ.filter fun i => stirlingDisplacement w i ≠ 0).card = 0} = 1 :=
  (card_stirling_displacement_nonzero_parts 0).trans catalan_zero

example : Nat.card {w : Fin (2 * 2) → ℕ // IsStirlingPermutation 2 w ∧
    (Finset.univ.filter fun i => stirlingDisplacement w i ≠ 0).card = 2} = 2 :=
  (card_stirling_displacement_nonzero_parts 2).trans catalan_two

example : Nat.card {w : Fin (2 * 3) → ℕ // IsStirlingPermutation 3 w ∧
    (Finset.univ.filter fun i => stirlingDisplacement w i ≠ 0).card = 3} = 5 :=
  (card_stirling_displacement_nonzero_parts 3).trans catalan_three

example : (Finset.univ.filter fun i => stirlingDisplacement (n := 2) ![1, 2, 2, 1] i ≠ 0).card =
    2 := by
  decide

example : (Finset.univ.filter fun i => stirlingDisplacement (n := 2) ![1, 1, 2, 2] i ≠ 0).card =
    3 := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.StirlingLuckyDisplacementNonzeroParts
