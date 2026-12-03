/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import MathlibExt.Probability.TotalVariationDistance

/-!
# Testing two constant population sizes from coalescent trees

Kim, Mossel, Rácz and Ross, *Can one hear the shape of a population history?*,
Theoretical Population Biology 100 (2015), 26–38, Section 3.2, Theorem 3.2
(arXiv:1402.2424v2; doi:10.1016/j.tpb.2014.12.002).

The observations are exact waiting times, not estimated times or sequence reads.
With `k` lineages the waiting time in `piMeasure n` has rate `k.choose 2`.
Multiplying time by the population size `N` gives rate `(k.choose 2) / N`.
The pairs that merge in a Kingman genealogy are chosen independently of the holding
times and of `N`. A common independent factor can therefore carry the ranked tree
topologies (and any independent randomization used by the decision rule).
-/

@[expose] public section

open MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Probability.TotalVariationDistance

namespace WantedExt.Biology.CoalescentSizeTesting

/-- Waiting times indexed by sample and number of surviving lineages. -/
abbrev WaitingTimes (n L : ℕ) := Fin L → (Finset.Icc 2 n : Finset ℕ) → ℝ

/-- Joint law of the holding times in `L` independent Kingman trees at constant size `N`.
The size rescales time, not the number of individuals or the number of trees. -/
noncomputable def sampleLaw (n L : ℕ) (N : ℝ) : Measure (WaitingTimes n L) :=
  Measure.pi fun _ : Fin L => (piMeasure n).map (fun t k => N * t k)

instance (n L : ℕ) (N : ℝ) : IsProbabilityMeasure (sampleLaw n L N) := by
  have hm : Measurable (fun (t : (Finset.Icc 2 n : Finset ℕ) → ℝ) k => N * t k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (piMeasure n))
  unfold sampleLaw
  infer_instance

/-- For sizes `N` and `(1 + η)N` with equal prior probabilities, deciding for the second size
on a measurable set `A` incurs the mean of the two misclassification probabilities. It is
at least `(1 - Υ)/2`, where `Υ` is the total variation distance of the observation laws.
The squared distance is bounded first by the single-tree Hellinger-affinity expression
and then by `L (n - 1) η² / 4`. Thus a fixed advantage needs order `η⁻²` waiting times.
The independent observation with common law `ρ` may in particular encode the tree topologies.
Source: Kim, Mossel, Rácz and Ross, Theorem 3.2 and equations (3.1)–(3.2). -/
theorem_wanted constantSize_testing_lowerBound {T : Type*} [MeasurableSpace T]
    (ρ : Measure T) [IsProbabilityMeasure ρ] (n L : ℕ) (hn : 2 ≤ n) (hL : 0 < L)
    (N η : ℝ) (hN : 0 < N) (hη : 0 < η) :
    let μ := (sampleLaw n L N).prod ρ
    let ν := (sampleLaw n L ((1 + η) * N)).prod ρ
    let Υ := totalVariationDist μ ν
    (∀ A : Set (WaitingTimes n L × T), MeasurableSet A →
      (1 - Υ) / 2 ≤ (μ.real A + ν.real Aᶜ) / 2) ∧
    Υ ^ 2 ≤ 2 * L * (1 - (2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ∧
    2 * L * (1 - (2 * Real.sqrt (1 + η) / (2 + η)) ^ (n - 1)) ≤
      (L : ℝ) * (n - 1 : ℕ) * η ^ 2 / 4

end WantedExt.Biology.CoalescentSizeTesting
