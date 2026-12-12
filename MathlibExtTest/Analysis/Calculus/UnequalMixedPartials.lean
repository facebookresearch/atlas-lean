/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.UnequalMixedPartials

open UnequalMixedPartials

-- The numerator, denominator and origin convention are all observable.
example : exampleFun 0 0 = 0 ∧ exampleFun 2 1 = 6/5 ∧ exampleFun 1 2 = -(6/5) := by
  norm_num [exampleFun]

-- Each first slice derivative really exists, even at the singularity of the rational formula.
example : DifferentiableAt ℝ (fun t => exampleFun t 0) 0 ∧
    DifferentiableAt ℝ (exampleFun 0) 0 := continuous_first_partials.1 0 0

example : ContinuousAt (fun z : ℝ × ℝ => deriv (fun u => exampleFun u z.2) z.1) (0,0) ∧
    ContinuousAt (fun z : ℝ × ℝ => deriv (exampleFun z.1) z.2) (0,0) :=
  ⟨continuous_first_partials.2.1.continuousAt, continuous_first_partials.2.2.continuousAt⟩

-- The order of differentiation can be recovered from the signed numerical discrepancy.
example : deriv (fun t => deriv (exampleFun t) 0) 0 -
    deriv (fun t => deriv (fun u => exampleFun u t) 0) 0 = 2 := by
  rw [mixed_partial_values.2.1, mixed_partial_values.2.2]; norm_num

-- Neither order can be repaired by claiming continuity at the origin.
example (h : ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => deriv (fun u => exampleFun u t)
    z.1) z.2) (0,0)) : False := not_continuousAt_mixed_partials.1 h

example (h : ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => deriv (exampleFun t) z.2) z.1)
    (0,0)) : False := not_continuousAt_mixed_partials.2 h
