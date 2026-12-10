/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.GlobalRealInversion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

open RealAnalysis Function

-- No explicit inverse is needed for the strictly increasing cubic.
example : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ LeftInverse g (fun x => x + x ^ 3) ∧
    RightInverse g (fun x => x + x ^ 3) := by
  apply exists_contDiff_inverse_of_deriv_lower_bound (k := 1) (by fun_prop) zero_lt_one
  intro x
  have hx : HasDerivAt (fun y : ℝ => y + y ^ 3) (1 + 3 * x ^ 2) x := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub] using
      (hasDerivAt_id x).fun_add (hasDerivAt_pow 3 x)
  rw [hx.deriv]
  nlinarith [sq_nonneg x]
