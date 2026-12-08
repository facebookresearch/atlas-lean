/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Local average response in a nonseparable model
-/

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.LocalAverageResponse

public structure ResponseData where
  response : ℝ → ℝ
  finiteChange : ℝ → ℝ → ℝ
  isConditioningVector : Prop

/-- The local average response in the nonseparable model `Y = m(X, E)`, together with
its finite-change version and the predicate that the supplied observed vector `Z` is a
conditioning vector. The `response` field averages the derivative in the first argument of
`m`, keeping the conditional density fixed. The `finiteChange` field uses the density at the
initial regressor value. The `isConditioningVector` field is exactly equality of the conditional
laws of `E` given `(X, Z)` and given `Z`, almost everywhere under the joint law of `(X, Z)`.
Thus this predicate depends on `(E, X, Z, P)`, independently of the supplied density versions.

On a probability space, `X`, `E`, and `Z` are measurable and the structural model holds at
every outcome. The regressor is real and its law is absolutely continuous with respect to
Lebesgue measure; the unobservables and conditioning vector are finite real vectors.
Conditional densities are supplied versions of regular conditional distributions, identified
almost everywhere in the conditioning variables. We require nonnegative, normalized,
integrable density sections at all conditioning values, differentiability in the regressor at
every value, and integrability of both response integrands. The two response equations use
these supplied versions at every regressor value, including values of zero probability.
The conditioning-vector property instead compares conditional-law measures almost surely.

Source: J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for
nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102 (2005),
§2.1, equations (2.1) and (2.3), Assumption 2.1, and the finite-change parameter before (2.5).
https://doi.org/10.1111/j.1468-0262.2005.00609.x -/
public def_wanted localAverageResponse {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (E : Ω → (Fin n → ℝ)) (Z : Ω → (Fin k → ℝ))
    (m : ℝ → (Fin n → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ)
    (fXZ : ℝ → (Fin k → ℝ) → (Fin n → ℝ) → ℝ)
    (fZ : (Fin k → ℝ) → (Fin n → ℝ) → ℝ)
    (hX : Measurable X) (hE : Measurable E) (hZ : Measurable Z)
    (hModel : ∀ ω : Ω, Y ω = m (X ω) (E ω))
    (hContinuousRegressor : P.map X ≪ (volume : Measure ℝ))
    (hDensity : ∀ x : ℝ, Integrable (f x) volume ∧
      (∀ e : Fin n → ℝ, 0 ≤ f x e) ∧ (∫ e, f x e ∂volume) = 1)
    (hDensityXZ : ∀ (x : ℝ) (z : Fin k → ℝ), Integrable (fXZ x z) volume ∧
      (∀ e : Fin n → ℝ, 0 ≤ fXZ x z e) ∧ (∫ e, fXZ x z e ∂volume) = 1)
    (hDensityZ : ∀ z : Fin k → ℝ, Integrable (fZ z) volume ∧
      (∀ e : Fin n → ℝ, 0 ≤ fZ z e) ∧ (∫ e, fZ z e ∂volume) = 1)
    (hConditionalDensity : ∀ᵐ x ∂P.map X,
      condDistrib E X P x = volume.withDensity (fun e => ENNReal.ofReal (f x e)))
    (hConditionalDensityXZ : ∀ᵐ xz ∂P.map (fun ω => (X ω, Z ω)),
      condDistrib E (fun ω => (X ω, Z ω)) P xz =
        volume.withDensity (fun e => ENNReal.ofReal (fXZ xz.1 xz.2 e)))
    (hConditionalDensityZ : ∀ᵐ z ∂P.map Z,
      condDistrib E Z P z = volume.withDensity (fun e => ENNReal.ofReal (fZ z e)))
    (hDifferentiable : ∀ e : Fin n → ℝ, Differentiable ℝ (fun x => m x e))
    (hLocalIntegrable : ∀ x : ℝ,
      Integrable (fun e => deriv (fun t => m t e) x * f x e) volume)
    (hFiniteIntegrable : ∀ x'' x' : ℝ,
      Integrable (fun e => (m x'' e - m x' e) * f x' e) volume) :
    {β : ResponseData //
      (∀ x : ℝ, β.response x = ∫ e, deriv (fun t => m t e) x * f x e ∂volume) ∧
      (∀ x'' x' : ℝ, β.finiteChange x'' x' = ∫ e, (m x'' e - m x' e) * f x' e ∂volume) ∧
      (β.isConditioningVector ↔ ∀ᵐ xz ∂P.map (fun ω => (X ω, Z ω)),
        condDistrib E (fun ω => (X ω, Z ω)) P xz = condDistrib E Z P xz.2)}

end WantedExt.Economics.LocalAverageResponse
