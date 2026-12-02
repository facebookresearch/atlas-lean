/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.LuckyCarsDecreasing

/-! # Exact regressions for the one-based sum for decreasing lucky spots -/

open MetaMathlibExt MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

private def binomialSpotSum (n : ℕ) (j : Fin n) : ℚ :=
  ∑ i ∈ Finset.Icc 1 (n - j.val),
    ((n : ℚ) - i - j.val + 1) ^ 2 /
        ((n + 1 - i) * (n - j.val)) *
      Nat.choose (n - i + j.val) j.val *
      Nat.choose (n - j.val + i - 2) (i - 1)

-- The two decreasing preference lists are (0, 0) and (1, 0); both make spot 0 lucky.
example : (∑ i : Fin 2, (qDec 2 i 0 : ℚ)) = 2 ∧ binomialSpotSum 2 0 = 2 := by
  constructor
  · norm_num [Fin.sum_univ_two, qDec_eq, Nat.choose]
  · rw [binomialSpotSum, show Finset.Icc 1 (2 - (0 : Fin 2).val) = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [Nat.choose]

-- Only (1, 0) makes spot 1 lucky; the out-of-range car contributes zero.
example : (∑ i : Fin 2, (qDec 2 i 1 : ℚ)) = 1 ∧ binomialSpotSum 2 1 = 1 := by
  constructor
  · norm_num [Fin.sum_univ_two, qDec_eq, Nat.choose]
  · rw [binomialSpotSum, show Finset.Icc 1 (2 - (1 : Fin 2).val) = ({1} : Finset ℕ) by decide,
      Finset.sum_singleton]
    norm_num

example : (∑ i : Fin 2, (qDec 2 i 1 : ℚ)) = binomialSpotSum 2 1 :=
  card_dec_lucky_spot_eq_sum 2 1
