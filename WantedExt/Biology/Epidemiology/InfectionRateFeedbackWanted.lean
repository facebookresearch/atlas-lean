/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.InfectionRateFeedback
public import Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos

/-!
# Stability of restriction feedback on infections and hospital occupancy

The models, their equilibria and the characteristic-equation statements are in
`Domains.Biology.Epidemiology.InfectionRateFeedback` or among the existing declarations named in its
overview. `shiftedExpDelay_exists_root_re_pos` is proved in
`Domains.Biology.Epidemiology.InfectionRateFeedbackShiftedExpDelayExistsRootRePos`. This file
records the stability statements for the nonlinear controlled systems of Galante, Ravazzi, Garetto
and Leonardi, which rest on the principles of linearized stability for delay and ordinary
differential equations.

* `delayedFeedback_locallyStable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0`, `d > 0` and
  `γ d < π / 2`, the equilibrium `Ĩ⋆ = R₀ λ_C / σ` of the delayed feedback equation is locally
  asymptotically stable. The range `γ d < √5 - 1` is proved as
  `Domains.Biology.Epidemiology.InfectionRateFeedback.delayedFeedback_locallyStable_of_mul_lt`.
* `delayedFeedback_unstable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0` and `γ d > π / 2`, it is
  unstable.
* `IsDistributedFeedbackSolution`, `delayTransform`: the feedback equation with a distributed
  delay, whose restriction `ρ(t) = max {1, ∫_{τ > 0} 𝔣_d(τ) λ_U(t - τ) dτ / λ_C}` averages the
  new-infection rate over the delay density `𝔣_d`, and the Laplace transform `𝔉_d` of `𝔣_d`.
* `distributedFeedback_locallyStable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0` and a probability
  density `𝔣_d` on `(0, ∞)` such that every root of `z + γ 𝔉_d(z) = 0` has negative real part,
  `Ĩ⋆` is locally asymptotically stable (Theorem 2).
* `expDelayFeedback_locallyStable`: with the exponential density `δ e^{-δ τ}`, `δ > 0`, `Ĩ⋆` is
  locally asymptotically stable (Corollary 2).
* `shiftedExpDelayFeedback_locallyStable`, `shiftedExpDelayFeedback_unstable`: with the shifted
  exponential density `δ e^{-δ (τ - d)} 𝟙_{τ ≥ d}`, `δ > 0`, `Ĩ⋆` is locally asymptotically
  stable for `0 ≤ d < d⋆` and unstable for `d > d⋆`, where
  `d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ` (Corollary 3).
* `hospitalFeedback_locallyStable`: for `σ, γ, φ, τ > 0`, nonnegative `f` and `r` with
  `E[r], E[r²] > 0`, `p^{IH}, p^{HT}` in `[0, 1]`, and controllers satisfying Assumption 1
  (`C¹`, value `1` at `0`, value `ρ_max` at the capacity thresholds, derivatives at least some
  `c > 0`), an equilibrium with `Ĩ⋆ ≠ 0` and totals `0 < H⋆ < H_max`, `0 < T⋆ < T_max` is
  locally asymptotically stable when `ρ_H(H⋆) > ρ_T(T⋆)`, or when `ρ_T(T⋆) > ρ_H(H⋆)` and
  `φ + τ > T⋆ ρ_T'(T⋆) γ / R₀`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

open Real Set Filter MeasureTheory
open scoped Topology
open Domains.Biology.Epidemiology.InfectionRateFeedback

/-- **Local asymptotic stability under a constant feedback delay (Theorem 1).** Let `γ > 0`,
`R₀ > 1`, `σ > 0`, `λ_C > 0`, `d > 0` and `γ d < π / 2`. For every `ε > 0` there is `η > 0`
such that every solution `Ĩ` of the delayed feedback equation whose history stays within `η`
of `Ĩ⋆ = R₀ λ_C / σ` on `[-d, 0]` stays within `ε` of `Ĩ⋆` on `[-d, ∞)` and converges to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eqs. (8)–(10). -/
theorem_wanted delayedFeedback_locallyStable {γ R0 σ lamC d : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hd : 0 < d) (hγd : γ * d < π / 2) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ, IsDelayedFeedbackSolution γ R0 σ lamC d φ I →
      (∀ s ∈ Icc (-d) 0, |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, -d ≤ t → |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Instability under a long constant feedback delay (Theorem 1).** Let `γ > 0`, `R₀ > 1`,
`σ > 0`, `λ_C > 0` and `γ d > π / 2`. There is `ε > 0` such that for every `η > 0` some
solution of the delayed feedback equation has history within `η` of `Ĩ⋆ = R₀ λ_C / σ` on
`[-d, 0]` and leaves the `ε`-neighbourhood of `Ĩ⋆` at some time `t ≥ 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 1 and its
proof, Eqs. (8)–(10). -/
theorem_wanted delayedFeedback_unstable {γ R0 σ lamC d : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hγd : π / 2 < γ * d) :
    ∃ ε > 0, ∀ η > 0, ∃ φ I : ℝ → ℝ, IsDelayedFeedbackSolution γ R0 σ lamC d φ I ∧
      (∀ s ∈ Icc (-d) 0, |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) ∧
      ∃ t, 0 ≤ t ∧ ε < |I t - feedbackEquilibrium R0 σ lamC|

/-! ### Distributed feedback delay -/

/-- **Laplace transform of a delay density.** For a function `𝔣_d` of the delay,
`delayTransform 𝔣_d z = ∫_{τ > 0} 𝔣_d(τ) e^{-z τ} dτ`, the transform `𝔉_d(z)`. Where the integrand
is not integrable on `(0, ∞)`, the integral, and so `delayTransform 𝔣_d z`, is `0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 2. -/
noncomputable def delayTransform (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (f τ : ℂ) * Complex.exp (-(z * τ))

/-- **Solution of the feedback equation with a distributed delay.** For a delay density `𝔣_d`
on `(0, ∞)`, `Ĩ` solves `Ĩ'(t) = γ (R₀ / ρ(t) - 1) Ĩ(t)` with the restriction
`ρ(t) = max {1, ∫_{τ > 0} 𝔣_d(τ) λ_U(t - τ) dτ / λ_C}` for the new-infection rate `λ_U = σ Ĩ`,
that is `ρ(t) = delayedRestriction σ λ_C (∫_{τ > 0} 𝔣_d(τ) Ĩ(t - τ) dτ)`, and history `φ` on
`(-∞, 0]`: `Ĩ = φ` on `(-∞, 0]`, `Ĩ` is continuous, for every `t ≥ 0` the function
`τ ↦ 𝔣_d(τ) Ĩ(t - τ)` is integrable on `(0, ∞)`, and at every `t ≥ 0` the right derivative of `Ĩ`
is `γ (R₀ / ρ(t) - 1) Ĩ(t)`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV, Eq. (6), and
Section IV-B, Theorem 2. -/
structure IsDistributedFeedbackSolution (γ R0 σ lamC : ℝ) (f φ I : ℝ → ℝ) : Prop where
  eqOn_history : EqOn I φ (Iic 0)
  continuous : Continuous I
  integrableOn : ∀ t, 0 ≤ t → IntegrableOn (fun τ => f τ * I (t - τ)) (Ioi 0)
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt I
      (γ * (R0 / delayedRestriction σ lamC (∫ τ in Ioi 0, f τ * I (t - τ)) - 1) * I t) (Ici t) t

/-- **Local asymptotic stability under a distributed feedback delay (Theorem 2).** Let `γ > 0`,
`R₀ > 1`, `σ > 0` and `λ_C > 0`, and let the delay density `𝔣_d` be a probability density on
`(0, ∞)`: nonnegative and integrable there, with integral `1`. Suppose every root `z ∈ ℂ` of
`z + γ 𝔉_d(z) = 0`, with `𝔉_d = delayTransform 𝔣_d`, has negative real part. Then for every
`ε > 0` there is `η > 0` such that every solution `Ĩ` of the feedback equation with delay density
`𝔣_d` whose history stays within `η` of `Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` stays within `ε` of `Ĩ⋆`
and converges to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Theorem 2 and its proof,
Eq. (11). -/
theorem_wanted distributedFeedback_locallyStable {γ R0 σ lamC : ℝ} {f : ℝ → ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hf : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ f τ)
    (hfi : IntegrableOn f (Ioi 0)) (hf1 : ∫ τ in Ioi 0, f τ = 1)
    (hroots : ∀ z : ℂ, z + γ * delayTransform f z = 0 → z.re < 0) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ, IsDistributedFeedbackSolution γ R0 σ lamC f φ I →
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Local asymptotic stability under an exponential feedback delay (Corollary 2).** Let
`γ > 0`, `R₀ > 1`, `σ > 0`, `λ_C > 0` and `δ > 0`, and let the delay density be
`𝔣_d(τ) = δ e^{-δ τ}` on `(0, ∞)`. Then for every `ε > 0` there is `η > 0` such that every
solution `Ĩ` of the feedback equation with delay density `𝔣_d` whose history stays within `η` of
`Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` stays within `ε` of `Ĩ⋆` and converges to `Ĩ⋆`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 2, and
Appendix G, Eq. (26). -/
theorem_wanted expDelayFeedback_locallyStable {γ R0 σ lamC δ : ℝ} (hγ : 0 < γ) (hR0 : 1 < R0)
    (hσ : 0 < σ) (hlam : 0 < lamC) (hδ : 0 < δ) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ,
      IsDistributedFeedbackSolution γ R0 σ lamC (fun τ => δ * exp (-(δ * τ))) φ I →
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Local asymptotic stability under a short shifted exponential feedback delay
(Corollary 3).** Let `γ > 0`, `R₀ > 1`, `σ > 0`, `λ_C > 0` and `δ > 0`, let
`0 ≤ d < d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`, and let the delay density
be `𝔣_d(τ) = δ e^{-δ (τ - d)}` for `τ ≥ d` and `0` otherwise. Then for every `ε > 0` there is
`η > 0` such that every solution `Ĩ` of the feedback equation with delay density `𝔣_d` whose
history stays within `η` of `Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` stays within `ε` of `Ĩ⋆` and converges
to `Ĩ⋆`. As `δ` grows from `0` to `∞`, `d⋆` grows from `1 / γ` to `π / (2 γ)`
(`MetaMathlibExt.ShiftedExponentialDelay.criticalDelay_strictMonoOn`, `tendsto_criticalDelay_zero`
and `tendsto_criticalDelay_atTop`).

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem_wanted shiftedExpDelayFeedback_locallyStable {γ R0 σ lamC δ d : ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hδ : 0 < δ) (hd : 0 ≤ d)
    (hdc : d < MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ) :
    ∀ ε > 0, ∃ η > 0, ∀ φ I : ℝ → ℝ,
      IsDistributedFeedbackSolution γ R0 σ lamC
        ((Ici d).indicator fun τ => δ * exp (-(δ * (τ - d)))) φ I →
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) →
      (∀ t, |I t - feedbackEquilibrium R0 σ lamC| ≤ ε) ∧
        Tendsto I atTop (𝓝 (feedbackEquilibrium R0 σ lamC))

/-- **Instability under a long shifted exponential feedback delay (Corollary 3).** Let `γ > 0`,
`R₀ > 1`, `σ > 0`, `λ_C > 0` and `δ > 0`, let
`d > d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`, and let the delay density be
`𝔣_d(τ) = δ e^{-δ (τ - d)}` for `τ ≥ d` and `0` otherwise. There is `ε > 0` such that for every
`η > 0` some solution of the feedback equation with delay density `𝔣_d` has history within `η` of
`Ĩ⋆ = R₀ λ_C / σ` on `(-∞, 0]` and leaves the `ε`-neighbourhood of `Ĩ⋆` at some time `t ≥ 0`.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem_wanted shiftedExpDelayFeedback_unstable {γ R0 σ lamC δ d : ℝ} (hγ : 0 < γ)
    (hR0 : 1 < R0) (hσ : 0 < σ) (hlam : 0 < lamC) (hδ : 0 < δ)
    (hdc : MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ < d) :
    ∃ ε > 0, ∀ η > 0, ∃ φ I : ℝ → ℝ,
      IsDistributedFeedbackSolution γ R0 σ lamC
        ((Ici d).indicator fun τ => δ * exp (-(δ * (τ - d)))) φ I ∧
      (∀ s ∈ Iic (0 : ℝ), |φ s - feedbackEquilibrium R0 σ lamC| ≤ η) ∧
      ∃ t, 0 ≤ t ∧ ε < |I t - feedbackEquilibrium R0 σ lamC|

/-- **Local asymptotic stability of hospital-based feedback (Theorem 3).** Let `σ, γ, φ, τ > 0`,
let the type fractions `f` and activities `r` be nonnegative with `E[r] > 0` and `E[r²] > 0`,
and let `p^{IH}, p^{HT}` take values in `[0, 1]`. Let `ρ_H` be `C¹` on `[0, H_max]` and `ρ_T`
`C¹` on `[0, T_max]`, with `ρ_H 0 = ρ_T 0 = 1`, `ρ_H H_max = ρ_T T_max = ρ_max`, and derivatives
at least some `c > 0` on `(0, H_max)` and `(0, T_max)` (Assumption 1). Let
`(I⋆, H⋆, T⋆)` be an equilibrium of the hospital-controlled model with `Ĩ⋆ ≠ 0` whose totals
satisfy `0 < ∑ H⋆ᵢ < H_max` and `0 < ∑ T⋆ᵢ < T_max`, and suppose either
`ρ_H(∑ H⋆ᵢ) > ρ_T(∑ T⋆ᵢ)`, or `ρ_T(∑ T⋆ᵢ) > ρ_H(∑ H⋆ᵢ)` and
`(∑ T⋆ᵢ) ρ_T'(∑ T⋆ᵢ) γ / R₀ < φ + τ` with `R₀ = basicReproductionNumber σ γ f r`. Then for every
`ε > 0` there is `η > 0` such that every solution whose initial states are within `η` of the
equilibrium in every component stays within `ε` of it in every component for all `t ≥ 0` and
converges to it.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section V, Assumption 1,
Proposition 3 and Theorem 3, Eqs. (13)–(15). -/
theorem_wanted hospitalFeedback_locallyStable {ι : Type*} [Fintype ι] {σ γ φ τ Hmax Tmax ρmax c : ℝ}
    {f r pIH pHT : ι → ℝ} {ρH ρT : ℝ → ℝ} {Is Hs Ts : ι → ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hφ : 0 < φ) (hτ : 0 < τ) (hf : ∀ i, 0 ≤ f i) (hr : ∀ i, 0 ≤ r i)
    (hm : 0 < meanActivity f r) (hm2 : 0 < secondActivityMoment f r)
    (hpIH : ∀ i, pIH i ∈ Icc 0 1) (hpHT : ∀ i, pHT i ∈ Icc 0 1)
    (hρHc : ContDiffOn ℝ 1 ρH (Icc 0 Hmax)) (hρTc : ContDiffOn ℝ 1 ρT (Icc 0 Tmax))
    (hρH0 : ρH 0 = 1) (hρT0 : ρT 0 = 1) (hρHm : ρH Hmax = ρmax) (hρTm : ρT Tmax = ρmax)
    (hc : 0 < c) (hρH' : ∀ x ∈ Ioo 0 Hmax, c ≤ deriv ρH x)
    (hρT' : ∀ x ∈ Ioo 0 Tmax, c ≤ deriv ρT x)
    (heq : IsHospitalEquilibrium σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax Is Hs Ts)
    (hIs : weightedInfected r Is ≠ 0) (hH : ∑ i, Hs i ∈ Ioo 0 Hmax)
    (hT : ∑ i, Ts i ∈ Ioo 0 Tmax)
    (hcond : ρT (∑ i, Ts i) < ρH (∑ i, Hs i) ∨ (ρH (∑ i, Hs i) < ρT (∑ i, Ts i) ∧
      (∑ i, Ts i) * deriv ρT (∑ i, Ts i) * γ / basicReproductionNumber σ γ f r < φ + τ)) :
    ∀ ε > 0, ∃ η > 0, ∀ I H T : ℝ → ι → ℝ,
      IsHospitalSolution σ γ φ τ f r pIH pHT ρH ρT Hmax Tmax ρmax I H T →
      (∀ i, |I 0 i - Is i| ≤ η ∧ |H 0 i - Hs i| ≤ η ∧ |T 0 i - Ts i| ≤ η) →
      (∀ t, 0 ≤ t → ∀ i, |I t i - Is i| ≤ ε ∧ |H t i - Hs i| ≤ ε ∧ |T t i - Ts i| ≤ ε) ∧
        ∀ i, Tendsto (fun t => I t i) atTop (𝓝 (Is i)) ∧
          Tendsto (fun t => H t i) atTop (𝓝 (Hs i)) ∧ Tendsto (fun t => T t i) atTop (𝓝 (Ts i))

end WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted
