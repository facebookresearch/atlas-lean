/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Caputo–Fabrizio derivative

The Caputo–Fabrizio derivative of order `α` replaces the power kernel of the Caputo derivative by
the exponential kernel `exp (-α (t - τ) / (1 - α))`:

  `ᶜᶠDᵅ u(t) = M / (1 - α) * ∫ τ in a..t, u'(τ) exp (-α (t - τ) / (1 - α))`,

with lower terminal `a` and a scaling factor `M`, the value `M(α)` of a normalisation function.

## Main definitions

* `caputoFabrizioDeriv M α a u t`: the Caputo–Fabrizio derivative of `u` at `t`.

## References

* C. Balzotti, M. D'Ovidio, A. C. Lai and P. Loreti, *Effects of fractional derivatives with
  different orders in SIS epidemic models*, Computation 9 (2021), 89,
  doi:10.3390/computation9080089; preprint arXiv:2107.02877, Section 1 and Section 3.
* M. Caputo and M. Fabrizio, *A new definition of fractional derivative without singular
  kernel*, Progr. Fract. Differ. Appl. 1 (2015), no. 2.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt

/-- **Caputo–Fabrizio derivative.** For an order `α`, a scaling factor `M` (in the literature the
value `M(α)` of a normalisation function with `M(0) = M(1) = 1`) and a lower terminal `a`, the
Caputo–Fabrizio derivative of `u : ℝ → ℝ` at `t` is
`M / (1 - α) * ∫ τ in a..t, u'(τ) * exp (-(α * (t - τ) / (1 - α)))`.

The derivative `u'` is Lean's `deriv u`, which is `0` at every point where `u` is not
differentiable; the interval integral is oriented and is `0` when the integrand is not interval
integrable; and at `α = 1` the factor `M / (1 - α)` is `M / 0 = 0`. The source defines the
operator for `u ∈ H¹((a, b))` and writes `α ∈ [0, 1]`; the formula needs `α < 1`. The definition
here takes any `u`, and applying it to absolutely continuous functions, as the SIS model built on
it does, is a modelling choice made here.

Source: Balzotti, D'Ovidio, Lai and Loreti (2021), arXiv:2107.02877, Section 1 and Section 3,
after Caputo and Fabrizio (2015). -/
def caputoFabrizioDeriv (M α a : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  M / (1 - α) * ∫ τ in a..t, deriv u τ * Real.exp (-(α * (t - τ) / (1 - α)))

/-- The Caputo–Fabrizio derivative vanishes at its lower terminal. -/
@[simp]
theorem caputoFabrizioDeriv_self (M α a : ℝ) (u : ℝ → ℝ) :
    caputoFabrizioDeriv M α a u a = 0 := by
  simp [caputoFabrizioDeriv]

/-- The Caputo–Fabrizio derivative of a constant function is `0`. -/
@[simp]
theorem caputoFabrizioDeriv_const (M α a c t : ℝ) :
    caputoFabrizioDeriv M α a (fun _ => c) t = 0 := by
  simp [caputoFabrizioDeriv]

end MetaMathlibExt
