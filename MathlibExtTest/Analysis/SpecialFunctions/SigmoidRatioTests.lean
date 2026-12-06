/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for `Real.sigmoid_div_sigmoid_neg`

* At `x = 0` both values of the logistic function are `1/2`, and the ratio is `e^0 = 1`.
* At `x = log 3`, `σ(log 3) = 3/4` and `σ(-log 3) = 1/4`, and the ratio is `e^{log 3} = 3`.
-/

namespace MathlibExtTest.SigmoidRatio

example : Real.sigmoid 0 / Real.sigmoid (-0) = 1 := by
  rw [Real.sigmoid_div_sigmoid_neg, Real.exp_zero]

example : Real.sigmoid (Real.log 3) = 3 / 4 := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

example : Real.sigmoid (-Real.log 3) = 1 / 4 := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_log (by norm_num)]
  norm_num

example : Real.sigmoid (Real.log 3) / Real.sigmoid (-Real.log 3) = 3 := by
  rw [Real.sigmoid_div_sigmoid_neg, Real.exp_log (by norm_num)]

end MathlibExtTest.SigmoidRatio
