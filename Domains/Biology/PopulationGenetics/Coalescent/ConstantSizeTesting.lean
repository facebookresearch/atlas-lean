/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Kingman

/-!
# Holding times of independent Kingman trees at a constant population size

The joint law of the holding times of `L` independent Kingman genealogies, each of a sample of
`n` gene copies, in a population of constant size `N`: the observations of Kim, Mossel, Rácz and
Ross, *Can one hear the shape of a population history?*, Theoretical Population Biology 100
(2015), 26–38, Section 3.2 (arXiv:1402.2424v2; doi:10.1016/j.tpb.2014.12.002).

Units. As in the source, a pair of lineages coalesces at rate `1 / N`. Here `N` is the size of a
haploid population, its number of gene copies (`M` in the conventions of
`Domains/Biology/README.md`), and time is measured in generations: `k` lineages coalesce at rate
`(k.choose 2) / N` per generation, the Wright–Fisher rate of `tendsto_coalescence_rate`. These
holding times are those of `piMeasure n`, which are in units of `N` generations, multiplied by
`N`. The size rescales time, not the number of gene copies sampled or the number of trees.

The observations are exact waiting times, not estimated times or sequence reads. The pairs that
merge in a Kingman genealogy are chosen independently of the holding times and of `N`, so the
ranked tree topologies are not part of this law.
-/

@[expose] public section

open MeasureTheory

namespace Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting

open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- Waiting times indexed by tree and by number of surviving lineages: `w i k` is the time
during which tree `i` has exactly `k` lineages, for `2 ≤ k ≤ n`. -/
abbrev WaitingTimes (n L : ℕ) := Fin L → (Finset.Icc 2 n : Finset ℕ) → ℝ

/-- Joint law of the holding times of `L` independent Kingman trees, each of a sample of `n`
gene copies, in a haploid population of constant size `N` (its number of gene copies), with time
measured in generations: while `k` lineages remain, each pair coalesces at rate `1 / N`, so the
holding time is exponential with rate `(k.choose 2) / N`. These are the holding times of
`piMeasure n`, in units of `N` generations, multiplied by `N`. -/
noncomputable def sampleLaw (n L : ℕ) (N : ℝ) : Measure (WaitingTimes n L) :=
  Measure.pi fun _ : Fin L => (piMeasure n).map (fun t k => N * t k)

instance (n L : ℕ) (N : ℝ) : IsProbabilityMeasure (sampleLaw n L N) := by
  have hm : Measurable (fun (t : (Finset.Icc 2 n : Finset ℕ) → ℝ) k => N * t k) :=
    Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
  have := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (piMeasure n))
  unfold sampleLaw
  infer_instance

end Domains.Biology.PopulationGenetics.Coalescent.ConstantSizeTesting
