/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.TimeDependentSIREradication
public import MathlibExt.Analysis.Convex.Semiconcave
public import MathlibExt.Analysis.ViscositySolution.Basic

/-!
# Minimum eradication time of the SIR model with time-dependent rates

Jang and Kim's three theorems on the value functions of the eradication-time problem for the
controlled SIR model with time-dependent rates
(`Domains.Biology.Epidemiology.TimeDependentSIREradication`), stated together as
`minimumEradicationTime_timeDependentRates`:

* the upper value function `ū` is upper semicontinuous and a viscosity subsolution, and the lower
  value function `u̲` is lower semicontinuous and a viscosity supersolution, of
  `-∂ₜu + β(t) x y ∂ₓu + x (∂ₓu)₊ + (γ(t) - β(t) x) y ∂ᵧu = 1` (Theorem 1);
* for every `μ₀ > 0`, every small enough threshold `μ` makes `ū = u̲` on
  `[0, ∞) × [μ₀, ∞) × [0, ∞)`; this common value `u` is then a viscosity solution, determined
  among nonnegative continuous viscosity solutions by its values on part of the boundary
  (Theorem 2);
* if the rates are constant after time `log(μ₀ / μ) / (2 γ_hi)`, then `u` is locally
  semiconcave (Theorem 3).

## References

* J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with time-dependent
  coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980,
  <https://doi.org/10.1090/proc/17156>; numbering as in arXiv:2311.14657v1, Theorems 1, 2 and 3
  and Section 4.1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TimeDependentSIREradicationWanted

open Set
open Domains.Biology.Epidemiology.TimeDependentSIREradication
open MathlibExt.Analysis.ViscositySolution MathlibExt.Analysis.Convex.Semiconcave

/-- **Minimum eradication time of an SIR epidemic with time-dependent rates** (Theorems 1, 2 and
3 of the source). Let `0 < β_lo ≤ β_hi` and `0 < γ_lo ≤ γ_hi`, let the rates `β, γ` be continuous
on `[0, ∞)` with `β(t) ∈ [β_lo, β_hi]` and `γ(t) ∈ [γ_lo, γ_hi]` for `t ≥ 0`, and let `Φ` be the
flow map of the controlled SIR system `S' = -β(s + t) S I - α(s + t) S`,
`I' = β(s + t) S I - γ(s + t) I`, `S(0) = x`, `I(0) = y` (`IsFlowMap`). For a threshold `μ`, let
`ū = upperValue Φ μ` and `u̲ = lowerValue Φ μ` be the infima, over the measurable controls `α`
with values in `[0, 1]`, of the last time `sup {s ≥ 0 : I(s) ≥ μ}` and of the time
`inf {s ≥ 0 : I(s + a) ≤ μ for all a ≥ 0}`, as functions of `(x, y, t)`. Write (1.2) for the
equation `-∂ₜu + β(t) x y ∂ₓu + x (∂ₓu)₊ + (γ(t) - β(t) x) y ∂ᵧu = 1` (`hamiltonian β γ = 0`),
with viscosity sub- and supersolutions tested by `C¹` functions (`IsViscositySubsolution`,
`IsViscositySupersolution`). Then:

1. For every `μ > 0`, `ū` is upper semicontinuous and `u̲` is lower semicontinuous on
   `[0, ∞) × [μ, ∞) × [0, ∞)`, and in `(0, ∞) × (μ, ∞) × (0, ∞)` `ū` is a viscosity
   subsolution and `u̲` a viscosity supersolution of (1.2).
2. For every `μ₀ > 0` there is `μ₁ ∈ (0, μ₀]`, chosen before the threshold, such that for every
   `μ ∈ (0, μ₁]`: `ū = u̲` on `[0, ∞) × [μ₀, ∞) × [0, ∞)`; `u := ū` is a viscosity solution of
   (1.2) in `(0, ∞) × (μ₀, ∞) × (0, ∞)`; and every function `v` that is nonnegative and
   continuous on `[0, ∞) × [μ₀, ∞) × [0, ∞)` (as in Section 4.1 of the source), is a viscosity
   solution of (1.2) in `(0, ∞) × (μ₀, ∞) × (0, ∞)`, and agrees with `u` where `y = μ₀` and
   `0 ≤ x ≤ γ_hi / β_lo`, where `x = 0`, and where `t = 0` and `0 ≤ x ≤ γ_hi / β_lo`, equals
   `u` on `[0, ∞) × [μ₀, ∞) × [0, ∞)`.
3. For such `μ`, if there are constants `β₀, γ₀` with `β(t) = β₀` and `γ(t) = γ₀` for all
   `t ≥ log(μ₀ / μ) / (2 γ_hi)`, then `u` is locally semiconcave in
   `(0, ∞) × (μ₀, ∞) × (0, ∞)`: on each convex compact subset `K` some `L` makes
   `u(x, y, t) - (L / 2)(x² + y² + t²)` concave (`LocallySemiconcaveOn`).

Source: J. Jang and Y. Kim, "On a minimum eradication time for the SIR model with
time-dependent coefficients", Proc. Amer. Math. Soc. 153 (2025) 2965–2980
(arXiv:2311.14657v1), Theorems 1, 2 and 3, Section 4.1. -/
theorem_wanted minimumEradicationTime_timeDependentRates
    {βlo βhi γlo γhi : ℝ} (hβlo : 0 < βlo) (hβ : βlo ≤ βhi) (hγlo : 0 < γlo) (hγ : γlo ≤ γhi)
    {β γ : ℝ → ℝ} (hβc : ContinuousOn β (Ici 0)) (hγc : ContinuousOn γ (Ici 0))
    (hβmem : ∀ t, 0 ≤ t → β t ∈ Icc βlo βhi) (hγmem : ∀ t, 0 ≤ t → γ t ∈ Icc γlo γhi)
    {Φ : ℝ → ℝ → ℝ → (ℝ → ℝ) → ℝ → ℝ × ℝ} (hΦ : IsFlowMap β γ Φ) :
    (∀ μ : ℝ, 0 < μ →
      UpperSemicontinuousOn (upperValue Φ μ) (closedRegion μ) ∧
      LowerSemicontinuousOn (lowerValue Φ μ) (closedRegion μ) ∧
      IsViscositySubsolution (hamiltonian β γ) (openRegion μ) (upperValue Φ μ) ∧
      IsViscositySupersolution (hamiltonian β γ) (openRegion μ) (lowerValue Φ μ)) ∧
    ∀ μ₀ : ℝ, 0 < μ₀ → ∃ μ₁ ∈ Ioc 0 μ₀, ∀ μ ∈ Ioc 0 μ₁,
      (∀ z ∈ closedRegion μ₀, upperValue Φ μ z = lowerValue Φ μ z) ∧
      IsViscositySolution (hamiltonian β γ) (openRegion μ₀) (upperValue Φ μ) ∧
      (∀ v : StateTime → ℝ, (∀ z ∈ closedRegion μ₀, 0 ≤ v z) →
        ContinuousOn v (closedRegion μ₀) →
        IsViscositySolution (hamiltonian β γ) (openRegion μ₀) v →
        (∀ z ∈ closedRegion μ₀, z 1 = μ₀ → z 0 ≤ γhi / βlo → v z = upperValue Φ μ z) →
        (∀ z ∈ closedRegion μ₀, z 0 = 0 → v z = upperValue Φ μ z) →
        (∀ z ∈ closedRegion μ₀, z 2 = 0 → z 0 ≤ γhi / βlo → v z = upperValue Φ μ z) →
        ∀ z ∈ closedRegion μ₀, v z = upperValue Φ μ z) ∧
      ∀ β₀ γ₀ : ℝ, (∀ t, Real.log (μ₀ / μ) / (2 * γhi) ≤ t → β t = β₀ ∧ γ t = γ₀) →
        LocallySemiconcaveOn (upperValue Φ μ) (openRegion μ₀)

end WantedExt.Biology.Epidemiology.TimeDependentSIREradicationWanted
