/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ReporterScalingInvariance
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Biology.ReporterDiffusionModelWanted

/-- **Reporter diffusion model** (Finkenstädt et al. 2008, Section 2, Eq. (2)).
The model is the predicate on four real processes `M`, `P`, `WM`, `WP` defined below,
relative to deterministic mean trajectories `meanM`, `meanP` satisfying
`IsReporterSolution τ meanM meanP α δm δp` and measurement scales `sM, sP > 0`.
On a filtered probability space, `WM`, `WP` are independent standard Wiener processes,
adapted to the filtration with increments independent of its past. The continuous adapted
reporter processes satisfy, almost surely at each nonnegative time,
`M t = M 0 + ∫_0^t ζM du + ∫_0^t σM dWM` and
`P t = P 0 + ∫_0^t ζP du + ∫_0^t σP dWP`, where
`ζM = τ - δm * M`, `ζP = α * M - δp * P`,
`σM = √sM * √(τ + δm * M)` and `σP = √sP * √(α * M + δp * P)`.
Thus the drifts are net jump rates and the squared volatilities are the measurement scales
times the total jump rates. The definition is restricted to paths whose total jump rates
are nonnegative at every time almost surely, so the square roots have their molecular-rate
interpretation. The drift paths are interval integrable, and both volatility processes are
Itô-approximable on every finite interval for the repository's `L²` Itô integral.
These conditions specify a predicate, without asserting existence of a solution.

Source: B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper,
J. R. E. Davis, M. R. H. White, A. J. Millar and D. A. Rand,
"Reconstruction of transcriptional dynamics from gene reporter data using differential
equations", Bioinformatics 24 (2008), no. 24, 2901–2907, Section 2, Eq. (2),
https://doi.org/10.1093/bioinformatics/btn562. -/
def_wanted reporterDiffusionModel
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 mΩ) (τ meanM meanP : ℝ → ℝ) (α δm δp sM sP : ℝ) :
    { model : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) →
        (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop //
      ∀ M P WM WP,
        let ζM : ℝ≥0 → Ω → ℝ := fun t ω ↦ τ t - δm * M t ω
        let ζP : ℝ≥0 → Ω → ℝ := fun t ω ↦ α * M t ω - δp * P t ω
        let σM : ℝ≥0 → Ω → ℝ :=
          fun t ω ↦ Real.sqrt sM * Real.sqrt (τ t + δm * M t ω)
        let σP : ℝ≥0 → Ω → ℝ :=
          fun t ω ↦ Real.sqrt sP * Real.sqrt (α * M t ω + δp * P t ω)
        model M P WM WP ↔
          WantedExt.Biology.ReporterScalingInvarianceWanted.IsReporterSolution
            τ meanM meanP α δm δp ∧
          0 < sM ∧ 0 < sP ∧
          IsBrownianReal WM μ ∧ IsBrownianReal WP μ ∧
          Adapted F WM ∧ Adapted F WP ∧ Adapted F M ∧ Adapted F P ∧
          IndepFun (fun ω t ↦ WM t ω) (fun ω t ↦ WP t ω) μ ∧
          (∀ s t : ℝ≥0, s ≤ t →
            Indep (MeasurableSpace.comap (fun ω ↦ WM t ω - WM s ω) inferInstance)
              (F s) μ ∧
            Indep (MeasurableSpace.comap (fun ω ↦ WP t ω - WP s ω) inferInstance)
              (F s) μ) ∧
          (∀ᵐ ω ∂μ, Continuous (fun t ↦ M t ω) ∧ Continuous (fun t ↦ P t ω)) ∧
          (∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
            0 ≤ τ t + δm * M t ω ∧ 0 ≤ α * M t ω + δp * P t ω) ∧
          (∀ t : ℝ≥0, IsItoApproximable μ F σM t ∧ IsItoApproximable μ F σP t ∧
            ∀ᵐ ω ∂μ,
              IntervalIntegrable (fun u ↦ ζM u.toNNReal ω) volume 0 (t : ℝ) ∧
              IntervalIntegrable (fun u ↦ ζP u.toNNReal ω) volume 0 (t : ℝ) ∧
              M t ω = M 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), ζM u.toNNReal ω) +
                itoIntegral μ F WM σM t ω ∧
              P t ω = P 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), ζP u.toNNReal ω) +
                itoIntegral μ F WP σP t ω) }

end WantedExt.Biology.ReporterDiffusionModelWanted
