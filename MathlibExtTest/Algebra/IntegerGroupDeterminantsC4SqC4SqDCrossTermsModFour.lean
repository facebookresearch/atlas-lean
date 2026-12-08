/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour

/-!
# Tests for cross terms of the `d_i` modulo four

Each of the five congruences is applied to an integer array with positive and negative entries.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
INTEGERS 24 (2024), Article A30, Lemma 5 (`integers-2024-A30-lem-5`).
-/

namespace MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour

open MetaMathlibExt

example :
    (-260 : ℤ) ≡ 36 [ZMOD 4] ∧
      (128 : ℤ) ≡ 196 [ZMOD 4] ∧
      (234 : ℤ) ≡ 22 [ZMOD 4] ∧
      (-302 : ℤ) ≡ 70 [ZMOD 4] ∧
      (-288 : ℤ) ≡ 76 [ZMOD 4] := by
  let a : Fin 4 × Fin 4 → ℤ := fun p =>
    (![![3, -2, 5, 7], ![-4, 6, 1, 2], ![8, 1, -3, -5], ![2, -7, 4, 9]] :
      Fin 4 → Fin 4 → ℤ) p.1 p.2
  exact c4SqD_cross_terms_mod_four a

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour
