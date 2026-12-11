/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Local average response in a nonseparable model

For the nonseparable model `Y = m(X, E)` with a real regressor `X` and a vector `E` of
unobservables, this module defines the local average response, its finite-change version and
the property that an observed vector `Z` is a conditioning vector.

Source: J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for
nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102 (2005),
§2.1, equations (2.1) and (2.3), Assumption 2.1, and the finite-change parameter before (2.5).
https://doi.org/10.1111/j.1468-0262.2005.00609.x
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Economics.LocalAverageResponse

/-- **Local average response.** For a structural function `m` and a conditional density `f x`
of the unobservables given the regressor value `x`, the integral
`∫ e, ∂m/∂x (x, e) · f x e` of the derivative of `m` in its first argument against the
conditional density at `x`. Lean's conventions apply: `deriv` is `0` where `t ↦ m t e` is not
differentiable, and the integral is `0` when the integrand is not integrable. -/
noncomputable def localAverageResponseAt {n : ℕ} (m : ℝ → (Fin n → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ) : ℝ :=
  ∫ e, deriv (fun t => m t e) x * f x e ∂volume

/-- **Finite-change local average response.** For a structural function `m`, a conditional
density `f`, and regressor values `x''` and `x'`, the integral `∫ e, (m x'' e - m x' e) · f x' e`
of the change of `m` from `x'` to `x''` against the conditional density at the initial value
`x'`. Lean's convention applies: the integral is `0` when the integrand is not integrable. -/
noncomputable def finiteChangeResponse {n : ℕ} (m : ℝ → (Fin n → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) (x'' x' : ℝ) : ℝ :=
  ∫ e, (m x'' e - m x' e) * f x' e ∂volume

/-- **Conditioning vector.** The observed vector `Z` is a conditioning vector for the regressor
`X` and the unobservables `E` under `P` when the conditional law of `E` given `(X, Z)` equals
its conditional law given `Z`, almost everywhere under the joint law of `(X, Z)`. -/
def IsConditioningVector {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (E : Ω → (Fin n → ℝ)) (Z : Ω → (Fin k → ℝ)) : Prop :=
  ∀ᵐ xz ∂P.map (fun ω => (X ω, Z ω)),
    condDistrib E (fun ω => (X ω, Z ω)) P xz = condDistrib E Z P xz.2

end Domains.Economics.LocalAverageResponse
