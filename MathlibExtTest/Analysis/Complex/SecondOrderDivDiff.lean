/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SecondOrderDivDiff

/-!
# The second-order divided difference of a holomorphic function: API checks
-/

@[expose] public section

open MetaMathlibExt

/-- For `ψ = exp`, holomorphic on all of `ℂ`, the divided difference at `0` is entire. -/
example : DifferentiableOn ℂ (dslope (dslope Complex.exp 0) 0) Set.univ :=
  (differentiableOn_dslope_dslope isOpen_univ (Set.mem_univ 0)
    Complex.differentiable_exp.differentiableOn).1

/-- Its value at `0` is `exp''(0)/2 = 1/2`. -/
example : dslope (dslope Complex.exp 0) 0 0 = 1 / 2 := by
  rw [(differentiableOn_dslope_dslope isOpen_univ (Set.mem_univ 0)
    Complex.differentiable_exp.differentiableOn).2.2]
  simp [Complex.deriv_exp]

/-- The third divided difference of `exp` at `0` is entire. -/
example : DifferentiableOn ℂ ((Function.swap dslope 0)^[3] Complex.exp) Set.univ :=
  Complex.differentiableOn_iterate_dslope (isOpen_univ.mem_nhds (Set.mem_univ 0))
    Complex.differentiable_exp.differentiableOn 3

/-- Its value at `0` is the third Taylor coefficient `exp'''(0)/3! = 1/6`. -/
example : (Function.swap dslope 0)^[3] Complex.exp 0 = 1 / 6 := by
  rw [Complex.iterate_dslope_self (Complex.differentiable_exp.analyticAt 0) 3]
  simp [iteratedDeriv_succ, Complex.deriv_exp, Nat.factorial]

#check @differentiableOn_dslope_dslope
#check @Complex.differentiableOn_iterate_dslope
#check @Complex.iterate_dslope_self
