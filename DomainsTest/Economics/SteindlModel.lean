/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SteindlModel

/-!
# The Steindl model with growth rate 2 and reset rate 1

With growth rate `μ = 2` and reset rate `δ = 1`, the stationary exponent is `ζ = 1/2`: the
stationary density is `p∞(x) = e^{-x/2} / 2`, the share of log incomes above `1` is `e^{-1/2}`, and
the forward equation, applied to the stationary density through the transport condition, gives
`p∞' = -p∞ / 2`, as the formula does. A function that vanishes at `x = 0` is no transition.
-/

@[expose] public section

namespace DomainsTest.Economics.SteindlModel

open MeasureTheory Set Real Domains.Economics.SteindlModel

-- The stationary density at `0` is the reset flow `δ / μ = 1/2`.
example : stationaryDensity 2 1 0 = 1 / 2 := by
  norm_num [stationaryDensity]

-- The share of log incomes above `1`, that of incomes above `e`, is `e^{-1/2}`.
example : ∫ x in Ici 1, stationaryDensity 2 1 x = exp (-(1 / 2)) := by
  have h := (stationaryDensity_spec (μ := 2) (δ := 1) two_pos one_pos).2.2.2 (exp 1)
    (one_le_exp zero_le_one)
  rw [log_exp, exp_one_rpow] at h
  rw [h]

-- The forward equation of `transport_iff_forwardEquation`, applied to the stationary density, which
-- satisfies the transport condition by `stationaryDensity_spec`, gives its derivative.
example : deriv (fun x => stationaryDensity 2 1 x) 1 = -(1 / 2) * stationaryDensity 2 1 1 := by
  have hdiff : Differentiable ℝ (Function.uncurry fun x (_ : ℝ) => stationaryDensity 2 1 x) := by
    unfold stationaryDensity
    fun_prop
  have hfe := ((transport_iff_forwardEquation (δ := 1) two_pos hdiff.continuous.continuousOn
    fun x _ t _ => hdiff (x, t)).2.1
      (stationaryDensity_spec (μ := 2) (δ := 1) two_pos one_pos).2.1.2.2.2.2.2.2) 1 one_pos 1
      one_pos
  simp only [deriv_const'] at hfe
  linarith

-- A function that vanishes at `x = 0` is not a transition: the reset flow `δ / μ` is positive.
example (p₀ : ℝ → ℝ) : ¬ IsTransition 2 1 p₀ fun _ _ => 0 := by
  rintro ⟨-, -, -, -, -, hreset, -⟩
  have := hreset 1 one_pos
  norm_num at this

end DomainsTest.Economics.SteindlModel
