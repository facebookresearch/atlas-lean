/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.BooleanFunctions.KKL.WalshPartialSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Tests for Walsh partial sums on the uniform cube

* The character of `S = {0, 1}` at `x = (1, 1, 0)` is `(-1)^2 = 1`, and at `x = (1, 0, 0)` it is
  `(-1)^1 = -1`.
* Keeping every coefficient leaves distance `0`.
* Keeping no coefficient gives `∑_x f(x)² = 2^{|ι|} ∑_S f̂(S)²`.
-/

namespace CSLibExtTest.Complexity.BooleanFunctions.WalshPartialSum

open Finset StatMech.Probability

example : khc_walshChar ({0, 1} : Finset (Fin 3)) ![true, true, false] = 1 := by
  rw [khc_walshChar_eq_neg_one_pow,
    show #{i ∈ ({0, 1} : Finset (Fin 3)) | ![true, true, false] i = true} = 2 by decide]
  norm_num

example : khc_walshChar ({0, 1} : Finset (Fin 3)) ![true, false, false] = -1 := by
  rw [khc_walshChar_eq_neg_one_pow,
    show #{i ∈ ({0, 1} : Finset (Fin 3)) | ![true, false, false] i = true} = 1 by decide]
  norm_num

example (f : (Fin 2 → Bool) → ℝ) :
    ∑ x, (f x - ∑ S, khc_fourierCoeff f S * khc_walshChar S x) ^ 2 = 0 := by
  rw [khc_sum_sq_sub_walshPartialSum, compl_univ, sum_empty, mul_zero]

example (f : (Fin 2 → Bool) → ℝ) :
    ∑ x, f x ^ 2 = 2 ^ 2 * ∑ S, khc_fourierCoeff f S ^ 2 := by
  have h := khc_sum_sq_sub_walshPartialSum f ∅
  simpa using h

end CSLibExtTest.Complexity.BooleanFunctions.WalshPartialSum
