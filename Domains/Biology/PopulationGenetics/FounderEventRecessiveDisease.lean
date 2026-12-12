/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

/-!
# Fraction of recessive disease due to founder events

Reich, Thangaraj, Patterson, Price and Singh (2009) estimate, for endogamous groups, the fraction
of the cases of a recessive disease that are due to founder events rather than to consanguinity.
Consider the two alleles that one individual of the group carries at a locus, with a probability
measure `μ` on their outcomes. With probability `F` (Wright's fixation index from consanguinity)
the two alleles coalesce within the last few generations because the parents are related, the
measurable event `C`. Otherwise, with probability `D`, they coalesce more recently than a
reference event (in the source, the mixture of the group's ancestral populations) because of a
founder event specific to the group, the event `Cᶜ ∩ B`: `μ (Cᶜ ∩ B) = D * μ Cᶜ`. The two routes
to recent identity by descent are disjoint, with probabilities `F` and `D * (1 - F)`.

A case of the disease, the measurable event `K`, arises from homozygosity for alleles identical by
descent through one of the two routes: `K ⊆ C ∪ (Cᶜ ∩ B)`. As for a rare disease, the model
neglects every other route to homozygosity, such as two copies of the disease allele that are not
identical by descent. Identity by descent through either route produces a case with the same
probability `q`, as when the shared allele carries the disease allele with the same probability
whichever route made it shared: `μ (K ∩ C) = q * μ C` and `μ (K ∩ (Cᶜ ∩ B)) = q * μ (Cᶜ ∩ B)`.
The source leaves this assumption implicit; it is what makes the share of the cases that a route
accounts for equal its share of recent identity by descent. Without it the share can differ: with
`F = 1 / 10` and `D = 1 / 3`, a case probability `1` through consanguinity and `1 / 6` through the
founder event make the founder event account for `1 / 3` of the cases, not `3 / 4`.

## Main result

* `recessive_fraction_founder_events`: under these hypotheses, with `q ≠ 0`, the conditional
  probability of the founder route `Cᶜ ∩ B` given `K` is `D * (1 - F) / (F + D * (1 - F))`. If
  `F + D * (1 - F) = 0`, then `K` has probability `0` and both sides are `0`, as a conditional
  probability given an event of probability `0` is `0` and `x / 0 = 0`.

## References

* D. Reich, K. Thangaraj, N. Patterson, A. L. Price and L. Singh, *Reconstructing Indian
  population history*, Nature 461 (2009), 489–494, footnote to Table 2.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.FounderEventRecessiveDisease

open MeasureTheory ProbabilityTheory

/-- **Fraction of recessive disease due to founder events.** Let `μ` be a probability measure on
the outcomes for the two alleles that one individual of an endogamous group carries at a locus.
Let `C` be the measurable event that the two alleles coalesce within the last few generations
because the parents are related, of probability `F` (Wright's fixation index from consanguinity).
Let `B` be the event that they coalesce more recently than a reference event (in the source, the
mixture of the group's ancestral populations) because of a founder event specific to the group,
which happens otherwise with probability `D`: `μ (Cᶜ ∩ B) = D * μ Cᶜ`, so that `D` is the
conditional probability of `B` given `Cᶜ` when `F < 1`. The two routes to recent identity by
descent, `C` and `Cᶜ ∩ B`, are disjoint, of probabilities `F` and `D * (1 - F)`. Let `K` be the
measurable event that the individual is a case of a recessive disease, and suppose that cases
arise from homozygosity for alleles identical by descent through one of the two routes,
`K ⊆ C ∪ (Cᶜ ∩ B)`, with the same probability `q ≠ 0` through either route:
`μ (K ∩ C) = q * μ C` and `μ (K ∩ (Cᶜ ∩ B)) = q * μ (Cᶜ ∩ B)`. Then the fraction of the cases
attributable to founder events rather than consanguinity, the conditional probability of
`Cᶜ ∩ B` given `K`, is

`D * (1 - F) / (F + D * (1 - F))`.

If `F + D * (1 - F) = 0`, then `K` has probability `0` and both sides are `0`, as a conditional
probability given an event of probability `0` is `0` and `x / 0 = 0`.

Source: D. Reich, K. Thangaraj, N. Patterson, A. L. Price and L. Singh, "Reconstructing Indian
population history", *Nature* 461 (2009), 489–494, footnote to Table 2 (fraction of recessive
diseases due to founder events), <https://doi.org/10.1038/nature08365> (PMC2842210). -/
theorem recessive_fraction_founder_events {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C B K : Set Ω} (hC : MeasurableSet C) (hK : MeasurableSet K)
    {F D q : ℝ} (hF : μ.real C = F) (hD : μ.real (Cᶜ ∩ B) = D * μ.real Cᶜ)
    (hcase : K ⊆ C ∪ (Cᶜ ∩ B)) (hq : q ≠ 0) (hqC : μ.real (K ∩ C) = q * μ.real C)
    (hqB : μ.real (K ∩ (Cᶜ ∩ B)) = q * μ.real (Cᶜ ∩ B)) :
    μ[|K].real (Cᶜ ∩ B) = D * (1 - F) / (F + D * (1 - F)) := by
  have hCc : μ.real Cᶜ = 1 - F := by rw [probReal_compl_eq_one_sub hC, hF]
  -- The cases outside `C` are the cases on the founder route.
  have hdiff : K \ C = K ∩ (Cᶜ ∩ B) := by
    ext ω
    exact ⟨fun h ↦ ⟨h.1, (hcase h.1).resolve_left h.2⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  have hfounder : μ.real (K ∩ (Cᶜ ∩ B)) = q * (D * (1 - F)) := by rw [hqB, hD, hCc]
  have hcases : μ.real K = q * (F + D * (1 - F)) := by
    rw [← measureReal_inter_add_sdiff (s := K) hC, hdiff, hfounder, hqC, hF]
    ring
  rw [measureReal_def, cond_apply hK, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, hcases, hfounder, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hq, one_mul,
    div_eq_inv_mul]

end Domains.Biology.PopulationGenetics.FounderEventRecessiveDisease
