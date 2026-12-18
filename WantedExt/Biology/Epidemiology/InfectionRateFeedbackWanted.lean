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
public import Domains.Biology.Epidemiology.InfectionRateFeedbackHospitalFeedbackLocallyStable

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

end WantedExt.Biology.Epidemiology.InfectionRateFeedbackWanted
