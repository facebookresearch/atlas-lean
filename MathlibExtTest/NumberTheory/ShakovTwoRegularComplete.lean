/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShakovTwoRegularComplete

/-!
# Tests for `MathlibExt.NumberTheory.ShakovTwoRegularComplete`

Focused nonzero positive tests for both public theorems plus negative boundary tests.
-/

namespace ShakovTwoRegularTest

open MathlibExt.NumberTheory.ShakovTwoRegularWanted

/-- Positive test for `integerPairTree_nodeAtPath_dvd` on the path `[false, true]` → `(5, 3)`. -/
example : ∃ d m : ℕ, integerPairTree.nodeAtPath [false, true] = ((d : ℚ), (m : ℚ)) ∧
    1 ≤ d ∧ d ∣ m ^ 2 + 1 :=
  integerPairTree_nodeAtPath_dvd [false, true]

/-- Positive test for `integerPairTree_nodeAtPath_dvd` on `[true, true, false]` → `(5, 7)`. -/
example : ∃ d m : ℕ, integerPairTree.nodeAtPath [true, true, false] = ((d : ℚ), (m : ℚ)) ∧
    1 ≤ d ∧ d ∣ m ^ 2 + 1 :=
  integerPairTree_nodeAtPath_dvd [true, true, false]

/-- Positive test for `existsUnique_integerPairTree_nodeAtPath` on `(5, 3)` (`5 ∣ 3^2 + 1`). -/
example : ∃! w : List Bool, integerPairTree.nodeAtPath w = ((5 : ℚ), (3 : ℚ)) :=
  existsUnique_integerPairTree_nodeAtPath 5 3 (by norm_num) ⟨2, by norm_num⟩

/-- Positive test for `existsUnique_integerPairTree_nodeAtPath` on `(13, 5)` (`13 ∣ 5^2 + 1`). -/
example : ∃! w : List Bool, integerPairTree.nodeAtPath w = ((13 : ℚ), (5 : ℚ)) :=
  existsUnique_integerPairTree_nodeAtPath 13 5 (by norm_num) ⟨2, by norm_num⟩

/-- Negative boundary test: `(3, 1)` satisfies `1 ≤ 3` but fails `3 ∣ 1^2 + 1`, so it never
appears anywhere on `integerPairTree`. -/
example : ∀ w : List Bool, integerPairTree.nodeAtPath w ≠ ((3 : ℚ), (1 : ℚ)) := by
  intro w hw
  obtain ⟨d, m, hdm, _, hdvd⟩ := integerPairTree_nodeAtPath_dvd w
  rw [hw] at hdm
  have hd : d = 3 := by exact_mod_cast (Prod.mk.inj hdm).1.symm
  have hm : m = 1 := by exact_mod_cast (Prod.mk.inj hdm).2.symm
  subst hd; subst hm
  norm_num at hdvd

/-- Negative boundary test: `(0, 0)` violates `1 ≤ d` and never appears on `integerPairTree`. -/
example : ∀ w : List Bool, integerPairTree.nodeAtPath w ≠ ((0 : ℚ), (0 : ℚ)) := by
  intro w hw
  obtain ⟨d, _, hdm, hd, _⟩ := integerPairTree_nodeAtPath_dvd w
  rw [hw] at hdm
  have hd0 : d = 0 := by exact_mod_cast (Prod.mk.inj hdm).1.symm
  omega

end ShakovTwoRegularTest
