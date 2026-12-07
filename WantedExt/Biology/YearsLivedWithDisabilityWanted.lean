/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.YearsLivedWithDisability

@[expose] public section

namespace WantedExt.Biology.YearsLivedWithDisabilityWanted

open Finset MeasureTheory ProbabilityTheory Domains.Biology.Epidemiology.YearsLivedWithDisability

/-- **Severity-weighted years lived with disability, with comorbidity adjustment.**
In a stratum of population size `N > 0`, the finite causes `k` have finite severity levels `s`,
prevalence counts `P k s ≥ 0`, and disability weights `w k s ∈ [0, 1]`. A measurable random
finite set `C` under a probability measure `μ` has state marginals `P k s / N`, independent
cause-specific parts, and almost surely at most one severity level of each cause.

For every finite weighted set, each present weight is at most its combined disability,
which is at most the minimum of `1` and the weight sum. Combined disability equals the sum
exactly when at most one weight is positive. The capped upper bound is strict if no weight
equals `1` and at least two weights are positive. Each present state's allocated disability
lies between `0` and its own weight. Each cause's adjusted YLD is at most its unadjusted YLD,
with equality exactly when, almost surely, each positive-weight state of that cause is the
only positive-weight state present.

The imported model defines `yld P w = ∑ s, P s * w s`, reported as `100000 * yld P w / N`,
and supplies `directlyStandardizedRate_yld` for reference age sizes. It defines combined
disability as `1 - ∏ i ∈ C, (1 - w i)` and allocation as the state's weight times combined
disability divided by the weight sum. Empty and all-zero sets give zero disability and
allocation. `comorbidityAdjustedYLD` is population times expected allocation to the cause;
simulation estimates this expectation. Independence and severity exclusivity record the
source's sampling model; the cause-level inequality and equality characterization hold
without them.

Source: GBD 2021 Osteoarthritis Collaborators, "Global, regional, and national burden of
osteoarthritis, 1990–2020 and projections to 2050: a systematic analysis for the Global Burden
of Disease Study 2021", The Lancet Rheumatology 5 (2023), e508–e522, Methods and appendix,
pp 7–8, https://doi.org/10.1016/S2665-9913(23)00163-7. -/
public theorem_wanted comorbidityAdjustedYLD_le_yld_of_iIndepFun
    {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : κ → Type*} [∀ k, Fintype (σ k)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Ω → Finset (Σ k, σ k)} (hC : Measurable C)
    {w : (k : κ) → σ k → ℝ} (hw : ∀ k s, w k s ∈ Set.Icc (0 : ℝ) 1)
    {N : ℝ} (hN : 0 < N) {P : (k : κ) → σ k → ℝ} (hPnonneg : ∀ k s, 0 ≤ P k s)
    (hP : ∀ k s, μ.real {ω | (⟨k, s⟩ : Σ k, σ k) ∈ C ω} = P k s / N)
    (hindep : iIndepFun (fun k ω => {i ∈ C ω | i.1 = k}) μ)
    (hexcl : ∀ᵐ ω ∂μ, ∀ i ∈ C ω, ∀ j ∈ C ω, i.1 = j.1 → i = j) (k : κ) :
    (∀ {ι : Type*} (v : ι → ℝ) (D : Finset ι), (∀ i ∈ D, v i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ∈ D, v i ≤ combinedDisability v D) ∧
        combinedDisability v D ≤ min 1 (∑ i ∈ D, v i) ∧
        (combinedDisability v D = ∑ i ∈ D, v i ↔ #{i ∈ D | 0 < v i} ≤ 1) ∧
        ((∀ i ∈ D, v i ≠ 1) → 1 < #{i ∈ D | 0 < v i} →
          combinedDisability v D < min 1 (∑ i ∈ D, v i)) ∧
        (∀ i ∈ D, 0 ≤ apportionedDisability v D i ∧
          apportionedDisability v D i ≤ v i)) ∧
      comorbidityAdjustedYLD μ N C w k ≤ yld (P k) (w k) ∧
      (comorbidityAdjustedYLD μ N C w k = yld (P k) (w k) ↔
        ∀ᵐ ω ∂μ, ∀ i ∈ C ω, i.1 = k → 0 < w i.1 i.2 →
          ∀ j ∈ C ω, 0 < w j.1 j.2 → j = i)

end WantedExt.Biology.YearsLivedWithDisabilityWanted
