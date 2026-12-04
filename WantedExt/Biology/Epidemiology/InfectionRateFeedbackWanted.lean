/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.InfectionRateFeedback

/-!
# Stability of restriction feedback on infections and hospital occupancy

The models, their equilibria and the characteristic-equation statements are in
`Domains.Biology.Epidemiology.InfectionRateFeedback` or among the existing declarations named in its
overview. This file records the stability statements for the nonlinear controlled systems of
Galante, Ravazzi, Garetto and Leonardi, which rest on the principles of linearized stability for
delay and ordinary differential equations, and the instability half of the shifted-exponential
critical delay.

* `delayedFeedback_locallyStable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0`, `d > 0` and
  `γ d < π / 2`, the equilibrium `Ĩ⋆ = R₀ λ_C / σ` of the delayed feedback equation is locally
  asymptotically stable. The range `γ d < √5 - 1` is proved as
  `Domains.Biology.Epidemiology.InfectionRateFeedback.delayedFeedback_locallyStable_of_mul_lt`.
* `delayedFeedback_unstable`: for `γ > 0`, `R₀ > 1`, `σ, λ_C > 0` and `γ d > π / 2`, it is
  unstable.
* `shiftedExpDelay_exists_root_re_pos`: for `γ, δ > 0` and `d > d⋆`, the shifted-exponential
  characteristic equation has a root with positive real part.
* `hospitalFeedback_locallyStable`: for `σ, γ, φ, τ > 0`, nonnegative `f` and `r` with
  `E[r], E[r²] > 0`, `p^{IH}, p^{HT}` in `[0, 1]`, and controllers satisfying Assumption 1
  (`C¹`, value `1` at `0`, value `ρ_max` at the capacity thresholds, derivatives at least some
  `c > 0`), an equilibrium with `Ĩ⋆ ≠ 0` and totals `0 < H⋆ < H_max`, `0 < T⋆ < T_max` is
  locally asymptotically stable when `ρ_H(H⋆) > ρ_T(T⋆)`, or when `ρ_T(T⋆) > ρ_H(H⋆)` and
  `φ + τ > T⋆ ρ_T'(T⋆) γ / R₀`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted

open Real Set Filter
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

/-- **A root in the right half-plane beyond the critical delay (Corollary 3).** Let `γ > 0`,
`δ > 0` and `d > d⋆ = MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ`. Then
`z ^ 2 + δ z + γ δ e^{-z d} = 0` has a root with positive real part.

Source: F. Galante, C. Ravazzi, M. Garetto and E. Leonardi, "Planning interventions in a
controlled pandemic: the COVID-19 case", arXiv:2207.03280, Section IV-B, Corollary 3, and
Appendix G, Eqs. (27)–(29). -/
theorem_wanted shiftedExpDelay_exists_root_re_pos {γ δ d : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hd : MetaMathlibExt.ShiftedExponentialDelay.criticalDelay γ δ < d) :
    ∃ z : ℂ, MetaMathlibExt.ShiftedExponentialDelay.charFun γ δ d z = 0 ∧ 0 < z.re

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
