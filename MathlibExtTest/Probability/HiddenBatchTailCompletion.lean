/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenBatchTailCompletion
import Mathlib.Tactic

/-! # Completing the suppressed bins of two independent-sum surveys

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, Foundations and Trends in Theoretical Computer Science 7(1–3),
§2.2.3, Theorem 2.21, p. 22. Vadhan analyzes sums of independent bounded variables. The tail-only
completion threshold for differently sized batches is local. -/

namespace HiddenBatchTailCompletionTest
open Polynomial

-- Degree six, batches two and three: suppressing one extra bin conceals the difference.
example (x : ℝ[X]) : let y := x + 1
    (y^3+C (3/2)*y)^2-(y^2+1)^3 = -C (3/4)*y^2-1 := by
  dsimp only
  have c : (C (3/2) : ℝ[X])*C (3/2)-3 = -C (3/4) := by
    simpa only [map_sub,map_neg,map_mul,map_ofNat] using
      congrArg (C : ℝ →+* ℝ[X]) (show (3/2:ℝ)*(3/2)-3= -(3/4) by norm_num)
  have b : (2 : ℝ[X])*C (3/2)=3 := by
    simpa only [map_mul,map_ofNat] using
      congrArg (C : ℝ →+* ℝ[X]) (show (2:ℝ)*(3/2)=3 by norm_num)
  linear_combination (x+1)^4*b+(x+1)^2*c

end HiddenBatchTailCompletionTest
