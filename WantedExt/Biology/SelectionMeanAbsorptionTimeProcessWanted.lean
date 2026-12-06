/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Domains.Biology.PopulationGenetics.Diffusion.SelectionTimes

/-!
# Mean absorption time under selection, process form
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace WantedExt.Biology.SelectionMeanAbsorptionTimeProcessWanted

open MathlibExt.Biology.PopulationGenetics.Diffusion (selectionMeanAbsorptionTime)
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
  (IsWrightFisherSolution absorptionTime)

/-- **Mean absorption time under selection, process form.** For a solution `X` of the
Wright–Fisher martingale problem with real selection coefficient `σ` under a probability
measure `μ`, started at `p` almost surely, the absorption time is integrable and its
expectation is `selectionMeanAbsorptionTime σ p`, in units of `2N` generations.
The hypotheses imply `p ∈ [0, 1]`; the cases `p = 0` and `p = 1` are included, with both
sides zero. The neutral case `σ = 0` is included as well.

Source: R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer
(2008), §7.6, Theorem 7.12 with `f = 1`; §7.7, Theorem 7.16 and (7.37); §7.8,
Example 7.26, (7.48), and Example 7.23, (7.43) for neutrality.
https://doi.org/10.1007/978-0-387-78168-6. Durrett's `γ` is `σ` here, with backward
generator `L_σ f(x) = x(1 - x) f''(x) / 2 + σ x(1 - x) f'(x)`. -/
theorem_wanted integral_absorptionTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {σ p : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsWrightFisherSolution σ ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = p) :
    Integrable (fun ω => (absorptionTime X ω : ℝ)) μ ∧
      ∫ ω, (absorptionTime X ω : ℝ) ∂μ = selectionMeanAbsorptionTime σ p

end WantedExt.Biology.SelectionMeanAbsorptionTimeProcessWanted
