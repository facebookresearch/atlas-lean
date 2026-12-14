/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HerdImmunityFinalSize

/-!
# Social-distancing strategies that approach the herd-immunity final size

The controlled SIR model `Ṡ = -ℛ(τ) S I`, `İ = ℛ(τ) S I - I` (time in units of the infectious
period), its integral-form solutions `IsSolution 1 1 ℛ S I`, the admissible controls `Ω_ℛ`
(`HerdImmunityFinalSize.controlSet`), the herd-immunity level `S* = min {1, 1 / R̄}`
(`HerdImmunityFinalSize.herdImmunity`) and the final susceptible fraction
`Φ_R(S, I) = SIRSingleSwitchIntervention.finalSusceptible R S I` of the constant-`R` flow are those
of `Domains.Biology.Epidemiology.HerdImmunityFinalSize`, which states and proves the equilibrium
set and final-size results of Sereno et al. (2021), Sections 2 and 3. This file adds the peak
prevalence of the constant-`R` flow (`peakPrevalence`), the single-interval constant distancing
(`singleIntervalControl`), and the control strategies of the source's Section 4 as far as its
proofs establish them (`control_strategies`).

## Main results

* `control_strategies` (wanted): a goldilocks single-interval distancing approaches the
  epidemiological control objective as `τf → ∞`, and so does a "wait, maintain, suspend"
  distancing, for every small enough initial prevalence.

## References

* J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
  "Minimizing the epidemic final size while containing the infected peak prevalence in SIR
  systems", arXiv:2111.05652v1 (2021), Section 3 (Definition 3.1) and Section 4 (Definition 4.1,
  Theorems 4.1 and 4.2, eq. (12)) with Appendix 2; published in Automatica 144 (2022), 110496,
  https://doi.org/10.1016/j.automatica.2022.110496.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FinalSizeOptimalDistancingWanted

open Real Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize (IsSolution)
open Domains.Biology.Epidemiology.SIRSingleSwitchIntervention (finalSusceptible)
open Domains.Biology.Epidemiology.HerdImmunityFinalSize (herdImmunity controlSet)

/-- **Peak prevalence of the constant-`R` flow.** Starting from `S` susceptible and `I` infected
under the constant reproduction number `R > 0`, the largest infected fraction reached is `I` when
`R S ≤ 1` (the infected fraction only decreases) and `S + I - (1 + log (R S)) / R` otherwise (the
value at `S = 1 / R` of the conserved quantity `S + I - (log S) / R`).

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652, Section 4.1 (the
peak `Î(R, S(τs), I(τs))` that defines `R̂si`). -/
noncomputable def peakPrevalence (R S I : ℝ) : ℝ :=
  if R * S ≤ 1 then I else S + I - (1 + log (R * S)) / R

/-- **Single-interval constant distancing.** The reproduction number is the constant `R` on the
window `[τs, τf]` and the value `R̄` without intervention at every other time.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652, Section 4.1
(single interval social distancing). -/
noncomputable def singleIntervalControl (Rmax R τs τf : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Icc τs τf then R else Rmax

/-- **Social-distancing strategies that approach the herd-immunity final size** (Sereno et al.,
Theorems 4.1 and 4.2). Let `0 < R_min ≤ R̄`, let `S* = min {1, 1 / R̄}` and let `I_max > 0` be
the largest prevalence the health system accepts. Start from `(S(0), I(0)) = (1 - ε, ε)` with
`ε > 0` and `S(0) > S*`. A family of controls indexed by the end `τf` of the intervention window
approaches the epidemiological control objective when, for every `η > 0` and every large enough
`τf`, the trajectory keeps `I(τ) ≤ I_max` for all `τ ≥ 0` and `S(τ)` ends within `η` of `S*`.

1. **Goldilocks distancing.** Let `(S, I)` be the trajectory without intervention, `τg ≥ 0` a time
   up to which `I ≤ I_max`, and `R_g ∈ [R_min, R̄]` such that from `(S(τg), I(τg))` the
   constant-`R_g` flow has final susceptible fraction `S*` and peak prevalence `I_max` (Definition
   4.1). Then the single-interval distancings with reproduction number `R_g` on `[τg, τf]`
   approach the objective as `τf → ∞`.
2. **"Wait, maintain, suspend".** If moreover `R_min ≤ 1` and `R̄ > 1`, then for every small
   enough `ε > 0` there are times `0 ≤ τs < τ1` and a constant `R ∈ [R_min, R̄]` such that the
   admissible controls equal to `R̄` before `τs`, to `1 / S(τ)` on `[τs, τ1)` (holding the
   prevalence constant), to `R` on `[τ1, τf]` and to `R̄` after `τf` (eq. (12)) approach the
   objective as `τf → ∞`.

The source states `0 < ε ≪ 1`; here it is "every small enough `ε`". Not stated:

* the uniqueness of the goldilocks distancing asserted in Theorem 4.1 — the source's proof does
  not establish it;
* the existence of an optimal control for the source's problem `P_opt` (Theorem 4.3) — the
  source's proof does not establish it.

The hypothesis `R_min ≤ 1` in clause 2 makes the maintaining control `1 / S(τ)` admissible, which
the source's proof of Theorem 4.2 uses without stating it. Like Theorem 4.2, clause 2 asserts
some suitable `τs`.

Source: J. Sereno, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas and A. H. González,
"Minimizing the epidemic final size while containing the infected peak prevalence in SIR
systems", arXiv:2111.05652v1 (2021), https://doi.org/10.48550/arXiv.2111.05652, Definitions 3.1
and 4.1, Theorems 4.1 and 4.2 and eq. (12), proofs in Appendix 2. -/
theorem_wanted control_strategies (Rmin Rmax Imax : ℝ) (hRmin : 0 < Rmin) (hle : Rmin ≤ Rmax)
    (hImax : 0 < Imax) :
    (∀ (ε τg Rg : ℝ) (S I : ℝ → ℝ), 0 < ε → herdImmunity Rmax < 1 - ε →
      IsSolution 1 1 (fun _ => Rmax) S I → S 0 = 1 - ε → I 0 = ε → 0 ≤ τg →
      (∀ τ ∈ Icc 0 τg, I τ ≤ Imax) → Rmin ≤ Rg → Rg ≤ Rmax →
      finalSusceptible Rg (S τg) (I τg) = herdImmunity Rmax →
      peakPrevalence Rg (S τg) (I τg) = Imax →
      ∀ η > 0, ∀ᶠ τf in atTop, ∀ S' I' : ℝ → ℝ,
        IsSolution 1 1 (singleIntervalControl Rmax Rg τg τf) S' I' → S' 0 = 1 - ε →
        I' 0 = ε → (∀ τ, 0 ≤ τ → I' τ ≤ Imax) ∧
          ∀ᶠ τ in atTop, |S' τ - herdImmunity Rmax| < η) ∧
    (Rmin ≤ 1 → 1 < Rmax → ∀ᶠ ε in 𝓝[>] 0, ∃ τs τ1 R : ℝ, 0 ≤ τs ∧ τs < τ1 ∧ Rmin ≤ R ∧
      R ≤ Rmax ∧ ∀ η > 0, ∀ᶠ τf in atTop, ∃ ρ S I : ℝ → ℝ,
        ρ ∈ controlSet Rmin Rmax τs τf ∧ IsSolution 1 1 ρ S I ∧ S 0 = 1 - ε ∧ I 0 = ε ∧
        (∀ t ∈ Ico τs τ1, ρ t = (S t)⁻¹) ∧ (∀ t ∈ Icc τ1 τf, ρ t = R) ∧
        (∀ τ, 0 ≤ τ → I τ ≤ Imax) ∧ ∀ᶠ τ in atTop, |S τ - herdImmunity Rmax| < η)

end WantedExt.Biology.Epidemiology.FinalSizeOptimalDistancingWanted
