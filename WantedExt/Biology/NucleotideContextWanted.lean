/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.NucleotideContextPValue

@[expose] public section

namespace WantedExt.Biology.NucleotideContextWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.NucleotideContext
open Domains.Biology.CancerGenomics.NucleotideContextPValue
open scoped BigOperators

/-- **Nucleotide-context test for cancer driver genes.** Fix a gene in a tumor cohort,
with synonymous count `s_g` and `n_g` nonsynonymous mutations at `positions`. The count vector
`v_g` records their multiplicities; a candidate `i : ι` includes its base substitution.
The supplied regional law `regional s_g` calibrates the megabase-scale passenger rate by the
synonymous count. Samples are grouped by the supplied Bayesian hierarchical clustering of
their mutational processes (`hgrouping`), then the supplied passenger-background fitting
routines obtain substitution and flanking counts from those groups (`hfit`). These routines
are inputs: the page specifies neither their hyperparameters nor a concrete regional law.

Each positive mutability is the substitution-type likelihood factor times one factor for
each flanking nucleotide. The finite window has distinct nonzero offsets, contains both
adjacent nucleotides (`hleft`, `hright`), and extends beyond them (`hextended`); no particular
width is fixed. The passenger null law factors into the regional count law and the
mutability-weighted multinomial positional
law. At equally occupied positions, adding a mutation at the less mutable position is less
probable. Count vectors encode unordered observed placements, including repeated hits.

The simulation estimate counts scenarios with at least `n_g` mutations AND strictly lower
joint null probability, divided by all `k > 0` simulated scenarios. Its population target is
`contextPValue`. If simulations are restricted to counts at least `n_g`, their conditional
fraction must be multiplied by the regional tail probability, as stated below. A small
regional tail or a small probability of lower-likelihood configurations gives a small
p-value; this expresses the two routes to significance without fixing a threshold.
Finiteness and nonemptiness of the candidate set ensure a normalized positional law, and
`0 < k` excludes an empty simulation denominator. The finite counting identity applies to any
realized simulation sequence; the test uses realizations drawn from `nullLaw`.

Source: F. Dietlein et al., "Identification of cancer driver genes based on nucleotide
context", Nature Genetics 52 (2020), 208–218, Results, "A framework for identifying driver
genes in cancer" (Eq. (1)) and "Context-dependent mutability of genomic positions", and the
Supplementary Note, https://doi.org/10.1038/s41588-019-0572-y (PMCID PMC7031046). -/
theorem_wanted nucleotide_context_test
    {ι S C Process T W : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype T] [Fintype W]
    (processes : S → Process)
    (bayesianHierarchicalClustering : (S → Process) → S → C)
    (groups : S → C) (hgrouping : groups = bayesianHierarchicalClustering processes)
    (fitTypeCounts : (S → C) → T → ℕ)
    (fitFlankCounts : (S → C) → T → W → Fin 4 → ℕ)
    (substitution : ι → T) (context : ι → W → Fin 4)
    (reference : T → Fin 4) (referenceFrequency : Fin 4 → W → Fin 4 → ℝ)
    (offset : W → ℤ) (hoffset : Function.Injective offset)
    (hflanking : ∀ w, offset w ≠ 0)
    (hleft : ∃ w, offset w = -1) (hright : ∃ w, offset w = 1)
    (hextended : ∃ w, 1 < |offset w|)
    (m : Mutability ι)
    (hfit : ∀ i, m.score i = compositeLikelihood (fitTypeCounts groups)
      (fitFlankCounts groups) reference referenceFrequency (substitution i) (context i))
    (regional : ℕ → PMF ℕ) (s_g n_g : ℕ)
    (positions : Fin n_g → ι) (v_g : ι → ℕ)
    (hpositions : ∀ i, v_g i = #{j : Fin n_g | positions j = i}) :
    (∑ i, v_g i = n_g) ∧
    (∀ i, 0 < m.score i ∧
      m.score i = typeLikelihood (fitTypeCounts groups) (substitution i) *
        ∏ w, flankLikelihood (fitTypeCounts groups) (fitFlankCounts groups)
          reference referenceFrequency (substitution i) w (context i w)) ∧
    (∀ v : ι → ℕ, (nullLaw (regional s_g) m v).toReal =
      ((regional s_g) (∑ i, v i)).toReal * positionalProb m (∑ i, v i) v) ∧
    ((nullLaw (regional s_g) m).map (fun v => ∑ i, v i) = regional s_g) ∧
    (∀ (n : ℕ) (v : ι → ℕ), ∑ i, v i = n →
      positionalProb m n v = (n.factorial : ℝ) / (∏ i, ((v i).factorial : ℝ)) *
        (∏ i, m.score i ^ v i) / (∑ i, m.score i) ^ n) ∧
    (∀ (u : ι → ℕ) (i j : ι), u i = u j → m.score i < m.score j →
      positionalProb m ((∑ a, u a) + 1) (u + Pi.single i 1) <
        positionalProb m ((∑ a, u a) + 1) (u + Pi.single j 1)) ∧
    (∀ v : ι → ℕ, v ∈ extremeSet (regional s_g) m v_g ↔
      n_g ≤ ∑ i, v i ∧ nullLaw (regional s_g) m v < nullLaw (regional s_g) m v_g) ∧
    (∀ (sims : ℕ → ι → ℕ) (k : ℕ), 0 < k →
      scenarioFraction (regional s_g) m v_g sims k =
        (#{j ∈ range k | n_g ≤ ∑ i, sims j i ∧
          nullLaw (regional s_g) m (sims j) < nullLaw (regional s_g) m v_g} : ℝ) / k) ∧
    (contextPValue (regional s_g) m v_g =
      ((nullLaw (regional s_g) m).toOuterMeasure
        {v | n_g ≤ ∑ i, v i ∧
          nullLaw (regional s_g) m v < nullLaw (regional s_g) m v_g}).toReal) ∧
    (contextPValue (regional s_g) m v_g =
      ((regional s_g).toOuterMeasure {n | n_g ≤ n}).toReal *
        ((nullLaw (regional s_g) m).toMeasure[
          {v | nullLaw (regional s_g) m v < nullLaw (regional s_g) m v_g} |
          {v | n_g ≤ ∑ i, v i}]).toReal) ∧
    (contextPValue (regional s_g) m v_g ≤
      ((regional s_g).toOuterMeasure {n | n_g ≤ n}).toReal) ∧
    (contextPValue (regional s_g) m v_g ≤
      ((nullLaw (regional s_g) m).toOuterMeasure
        {v | nullLaw (regional s_g) m v < nullLaw (regional s_g) m v_g}).toReal)

end WantedExt.Biology.NucleotideContextWanted
