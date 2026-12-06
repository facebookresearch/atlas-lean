/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linearized time-fractional calcium under the excess buffer approximation
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.LinearizedCalciumWanted

open MeasureTheory

/-- The Caputo derivative of a real history at positive time, for order in `(0, 1]`.
For fractional order, the history is differentiable inside the integration interval and its
weighted derivative is integrable. Endpoint values of the integrand do not affect the integral.
At order one the derivative is the ordinary derivative, without a gamma-factor formula. -/
def HasCaputoDerivAt (u : ℝ) (f : ℝ → ℝ) (v t : ℝ) : Prop :=
  0 < t ∧
    if u = 1 then HasDerivAt f v t
    else 0 < u ∧ u < 1 ∧
      DifferentiableOn ℝ f (Set.Ioo 0 t) ∧
      IntervalIntegrable (fun ξ => (t - ξ) ^ (-u) * deriv f ξ) volume 0 t ∧
      (1 / Real.Gamma (1 - u)) *
        (∫ ξ in (0 : ℝ)..t, (t - ξ) ^ (-u) * deriv f ξ) = v

/-- The solution predicate for the linearized time-fractional calcium model on the real line:
`Dₜᵘ C = D ∂ₓ²C - a C + b` for positive time, with `C(x, 0) = g(x)`, where
`0 < u ≤ 1`, `D > 0`, `a > 0`, and `b ≥ 0`. The subtype specifies the requested predicate
exactly; it does not assert existence or uniqueness of a solution for arbitrary initial data.

The excess buffer approximation replaces free buffer by its background concentration
`[B]∞`. Pump and channel fluxes are linearized in either `C ≪ K_SERCA` or `C ≫ K_SERCA`.
The coefficient `a` collects `k⁺[B]∞` and the linearized flux coefficients, and `b` collects
constant sources, including background calcium and ER release. No quantitative approximation
bound or separate formula for these aggregate coefficients is imposed.

This is a pointwise formulation: time histories are continuous up to the initial time,
the first and second spatial derivatives exist at positive time, and the fractional memory
integral satisfies the differentiability and integrability conditions in `HasCaputoDerivAt`.
No time derivative at zero is required. At `u = 1`, the evolution clause is precisely the
classical equation `∂ₜ C = D ∂ₓ²C - a C + b`.

Source: Vatsal VH, Jha BK, Singh TP, "To study the effect of ER flux with buffer on the
neuronal calcium", The European Physical Journal Plus 138 (2023),
https://doi.org/10.1140/epjp/s13360-023-04077-z, Eqs. (3)-(5), (14)-(16), (27)-(28). -/
public def_wanted linearizedCalciumModel (u D a b : ℝ) (g : ℝ → ℝ) :
    { isSolution : (ℝ → ℝ → ℝ) → Prop //
      ∀ C : ℝ → ℝ → ℝ, isSolution C ↔
        0 < u ∧ u ≤ 1 ∧ 0 < D ∧ 0 < a ∧ 0 ≤ b ∧
        (∀ x : ℝ, ContinuousOn (C x) (Set.Ici 0)) ∧
        (∀ x : ℝ, C x 0 = g x) ∧
        (∀ x t : ℝ, 0 < t →
          DifferentiableAt ℝ (fun y => C y t) x ∧
          DifferentiableAt ℝ (deriv (fun y => C y t)) x ∧
          HasCaputoDerivAt u (C x)
            (D * deriv (deriv (fun y => C y t)) x - a * C x t + b) t) }

end WantedExt.Biology.LinearizedCalciumWanted
