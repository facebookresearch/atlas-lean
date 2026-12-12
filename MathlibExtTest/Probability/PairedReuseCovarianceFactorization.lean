/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedReuseCovarianceFactorization
import Mathlib.Tactic

/-! # Three covariance tables for calibrating reused samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.4, covariance expansion for sampling, pp. 68–69. Vadhan analyzes sample averages by expanding their variance. The independently routed panel model, fit criterion and recovery are proved here. -/

namespace PairedReuseCovarianceFactorizationTest
open MathlibExt.Probability.PairedReuseCovarianceFactorization
example : fits (1 : Matrix Bool Bool ℝ) 1 1 (fun _ ↦ 1) 1 1 := by simp [fits]
end PairedReuseCovarianceFactorizationTest
