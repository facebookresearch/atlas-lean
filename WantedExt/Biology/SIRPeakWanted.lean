/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.SIRPeakWanted

open Filter MeasureTheory Set
open scoped Topology
open MathlibExt.Biology.Epidemiology.SIR

/-- **Peak prevalence and peak time of the normalized SIR epidemic.** For a positive-seed
solution in the initially growing regime, infectious prevalence attains its global maximum
on nonnegative times precisely when susceptibility equals the inverse reproduction number.
Its peak height is `I(0) + S(0) - R₀⁻¹ * (1 + log (R₀ * S(0)))`.

The cumulative infectious time `τ(t) = ∫₀ᵗ I(s) ds` has derivative `I(t)` on nonnegative times
(right derivative at zero) and range
`[0, τ∞)`, where `τ∞ = ∫₀∞ I(s) ds` is finite. The improper integral is represented by
an integrable set integral together with convergence of the truncated integrals.
In this time coordinate the compartments have the explicit exponential and affine formulas
below and solve `dS/dτ = -β S`, `dI/dτ = β S - γ`, `dR/dτ = γ`.
The inverse time is the integral of the reciprocal transformed infectious prevalence;
the peak is at `τp = log (R₀ * S(0)) / β` and physical time `time τp`.

The small-seed approximation is stated as convergence of the peak-height formula along
positive, initially growing initial data with susceptibility tending to one and infectious
prevalence tending to zero; no zero-seed epidemic is assumed. The initial removed fraction
for these data is `1 - s₀ n - i₀ n`. Positivity and integrability are conclusions.
The conserved quantity is supplied by `IsSolution.susceptible_mul_exp_eq`.

Source: M. Sadeghi, J. M. Greene and E. D. Sontag, "Universal features of epidemic models
under social distancing guidelines", Annual Reviews in Control 51 (2021), 426–440,
Appendix A, equations (33)–(41), https://doi.org/10.1016/j.arcontrol.2021.04.004. -/
public theorem_wanted peak_and_timeChange (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) :
    let R₀ := β / γ
    let τ : ℝ → ℝ := fun t => ∫ s in 0..t, I s
    let τEnd : ℝ := ∫ s in Ici (0 : ℝ), I s
    let σ : ℝ → ℝ := fun u => S 0 * Real.exp (-β * u)
    let ι : ℝ → ℝ := fun u => I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u
    let ρ : ℝ → ℝ := fun u => R 0 + γ * u
    let time : ℝ → ℝ := fun u => ∫ v in 0..u, (ι v)⁻¹
    let τp := Real.log (R₀ * S 0) / β
    IntegrableOn I (Ici 0) ∧
      0 < τEnd ∧ Tendsto τ atTop (𝓝 τEnd) ∧
      τ 0 = 0 ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt τ (I t) (Ici 0) t) ∧
      StrictMonoOn τ (Ici 0) ∧ τ '' Ici 0 = Ico 0 τEnd ∧
      (∀ t ∈ Ici (0 : ℝ),
        0 < S t ∧ 0 < I t ∧
        S t = σ (τ t) ∧ I t = ι (τ t) ∧ R t = ρ (τ t) ∧ time (τ t) = t) ∧
      (∀ u ∈ Ico 0 τEnd,
        0 < ι u ∧ IntervalIntegrable (fun v => (ι v)⁻¹) volume 0 u ∧
        0 ≤ time u ∧ τ (time u) = u ∧
        S (time u) = σ u ∧ I (time u) = ι u ∧ R (time u) = ρ u ∧
        HasDerivWithinAt (S ∘ time) (-β * σ u) (Ico 0 τEnd) u ∧
        HasDerivWithinAt (I ∘ time) (β * σ u - γ) (Ico 0 τEnd) u ∧
        HasDerivWithinAt (R ∘ time) γ (Ico 0 τEnd) u) ∧
      (∃ tp : ℝ, 0 < tp ∧
        IsMaxOn I (Ici 0) tp ∧ S tp = R₀⁻¹ ∧
        I tp = I 0 + S 0 - R₀⁻¹ * (1 + Real.log (R₀ * S 0)) ∧
        τp ∈ Ico 0 τEnd ∧ τ tp = τp ∧ tp = time τp ∧
        (∀ t ∈ Ici (0 : ℝ), IsMaxOn I (Ici 0) t ↔ S t = R₀⁻¹)) ∧
      (∀ s₀ i₀ : ℕ → ℝ,
        (∀ n, 0 < s₀ n ∧ 0 < i₀ n ∧ R₀⁻¹ < s₀ n) →
        Tendsto s₀ atTop (𝓝 1) → Tendsto i₀ atTop (𝓝 0) →
        Tendsto (fun n => i₀ n + s₀ n - R₀⁻¹ * (1 + Real.log (R₀ * s₀ n)))
          atTop (𝓝 (1 - R₀⁻¹ * (1 + Real.log R₀))))

end WantedExt.Biology.SIRPeakWanted
