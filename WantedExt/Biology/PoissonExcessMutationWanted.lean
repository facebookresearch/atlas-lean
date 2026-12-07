/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.HierarchicalCountMLEVarying
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.PoissonExcessMutationWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal
open MathlibExt.Biology.Omics.HierarchicalCount

/-- Trinucleotide-content expectation, with positive genome occurrence counts in the model. -/
noncomputable def trinucleotideExpectation {T : Type*} [Fintype T]
    (occurrences mutations genomeOccurrences : T → ℕ) : ℝ :=
  ∑ t, (occurrences t : ℝ) * mutations t / genomeOccurrences t

/-- The pooled rate of the elements assigned to a cluster. -/
noncomputable def fittedRate {I C : Type*} [Fintype I] [DecidableEq C]
    (cluster : I → C) (length : I → ℝ≥0) (counts : I → ℕ) (c : C) : ℝ :=
  pooledMean (fun i : {i // cluster i = c} => (length i.val : ℝ))
    (fun i => counts i.val)

/-- The fitted Poisson mean of an element, using its cluster rate and repeat-masked length. -/
noncomputable def fittedMean {I C : Type*} [Fintype I] [DecidableEq C]
    (cluster : I → C) (length : I → ℝ≥0) (counts : I → ℕ) (i : I) : ℝ≥0 :=
  Real.toNNReal (fittedRate cluster length counts (cluster i)) * length i

/-- Inclusive upper Poisson tail, including `p = 1` at an observed count of zero. -/
noncomputable def poissonUpperTail (mean : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonMeasure mean).real (Set.Ici n)

/-- The empirical CDF of a finite nonempty sample, counting values at or below the threshold. -/
noncomputable def empiricalCDF {I : Type*} [Fintype I] [Nonempty I]
    (values : I → ℝ) (x : ℝ) : ℝ :=
  letI : MeasurableSpace I := ⊤
  cdf ((Measure.uniformOfFinset (Finset.univ : Finset I)).map values) x

/-- The simulated-to-observed empirical CDF ratio, allowing different finite sample sizes. -/
noncomputable def fdrEstimate {I S : Type*} [Fintype I] [Nonempty I]
    [Fintype S] [Nonempty S] (observed : I → ℝ) (simulated : S → ℝ)
    (threshold : ℝ) : ℝ :=
  empiricalCDF simulated threshold / empiricalCDF observed threshold

/-- The Poisson excess-mutation procedure for candidate DNase I hypersensitive sites.
The assignment `cluster` is fixed after per-chromosome k-means clustering on five standardized
covariates: replication timing, chromatin status, GC content, local gene density, and the
trinucleotide expectation. The latter is the sum of element trinucleotide counts times the
genome mutation frequencies. Within a cluster, `neutralRate` is constant and counts follow
Poisson laws with mean equal to rate times repeat-masked length.

For a finite nonempty sample with positive lengths and positive genome trinucleotide
occurrence counts, the cluster rate estimate is the pooled count-to-length quotient and
maximizes the product of Poisson masses over nonnegative rates. This product explicitly
specifies the independent Poisson likelihood being optimized. Zero-count samples are included.
The fitted mean is this rate times the element length, and its test statistic is the inclusive
upper tail `1 - sum_{k < n} exp(-mean) mean^k / k!`. Its null law is discrete and differs from
the uniform law on `[0, 1]`.

Simulation uses every element's fitted mean and the same statistic in each of `R > 0`
replicates. The source uses `R = 100`: "We simulated the expected distribution of p from
100 random instances". The simulated empirical CDF pools all `Fin R × I` statistics,
so its sample size is `R * Fintype.card I`; the observed CDF uses the original elements.
Their ratio is the FDR estimate at thresholds with positive observed CDF. The simulated
empirical CDF is a finite-sample calibration, rather than an asserted equality to the exact
null CDF. Fitted means remain fixed from the observed counts across all replicates.

Finiteness, nonemptiness, positive lengths, positive genome occurrence counts, and a positive
replicate count make the source's quotients meaningful. Simulation requires the stated
marginal laws for every replicate and element.

Source: M. D'Antonio, D. Weghorn, A. D'Antonio-Chronowska et al., "Identifying DNase I
hypersensitive sites as driver distal regulatory elements in breast cancer",
Nature Communications 8 (2017), 436, Methods, "Identification of significantly mutated
breast DHSs in Filter 1", "Inference of mutation probability", "Test statistic p", and
"False discovery rate", equations (1)–(4), https://doi.org/10.1038/s41467-017-00100-x. -/
public theorem_wanted poisson_excess_mutation_test
    {I C T Ω Ωs : Type*} [Fintype I] [Nonempty I] [DecidableEq C] [Fintype T]
    [MeasurableSpace Ω] [MeasurableSpace Ωs]
    (cluster : I → C) (chromosome : I → ℕ)
    (hWithinChromosome : ∀ i j, cluster i = cluster j → chromosome i = chromosome j)
    (length : I → ℝ≥0) (counts : I → ℕ)
    (occurrences : I → T → ℕ) (mutations genomeOccurrences : T → ℕ)
    (hLength : ∀ i, 0 < length i) (hGenome : ∀ t, 0 < genomeOccurrences t)
    (neutralRate : C → ℝ≥0) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℕ)
    (hNeutral : ∀ i, HasLaw (X i) (poissonMeasure (neutralRate (cluster i) * length i)) P)
    (R : ℕ) (hReplicates : 0 < R)
    (Ps : Measure Ωs) [IsProbabilityMeasure Ps] (Y : Fin R → I → Ωs → ℕ)
    (hSimulated : ∀ r i,
      HasLaw (Y r i) (poissonMeasure (fittedMean cluster length counts i)) Ps) :
    letI : Nonempty (Fin R) := ⟨⟨0, hReplicates⟩⟩
    (∀ i, trinucleotideExpectation (occurrences i) mutations genomeOccurrences =
      ∑ t, (occurrences i t : ℝ) * mutations t / genomeOccurrences t) ∧
    (∀ i k, P.real {ω | X i ω = k} =
      Real.exp (-((neutralRate (cluster i) * length i : ℝ≥0) : ℝ)) *
        ((neutralRate (cluster i) * length i : ℝ≥0) : ℝ) ^ k / Nat.factorial k) ∧
    (∀ i, fittedRate cluster length counts (cluster i) =
      (∑ j : {j // cluster j = cluster i}, (counts j.val : ℝ)) /
        ∑ j : {j // cluster j = cluster i}, (length j.val : ℝ)) ∧
    (∀ i, 0 ≤ fittedRate cluster length counts (cluster i) ∧
      IsMaxOn
        (fun r : ℝ => ∏ j : {j // cluster j = cluster i},
          (poissonMeasure (Real.toNNReal r * length j.val)).real {counts j.val})
        (Set.Ici 0) (fittedRate cluster length counts (cluster i))) ∧
    (∀ i, (fittedMean cluster length counts i : ℝ) =
      fittedRate cluster length counts (cluster i) * length i) ∧
    (∀ i n, poissonUpperTail (fittedMean cluster length counts i) n =
      1 - ∑ k ∈ Finset.range n,
        (fittedMean cluster length counts i : ℝ) ^ k / Nat.factorial k *
          Real.exp (-(fittedMean cluster length counts i : ℝ))) ∧
    (∀ i, (poissonMeasure (fittedMean cluster length counts i)).map
      (poissonUpperTail (fittedMean cluster length counts i))
        (Set.range (poissonUpperTail (fittedMean cluster length counts i)))ᶜ = 0) ∧
    (∀ i, (poissonMeasure (fittedMean cluster length counts i)).map
      (poissonUpperTail (fittedMean cluster length counts i)) ≠
        volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ r i, HasLaw
      (fun ω => poissonUpperTail (fittedMean cluster length counts i) (Y r i ω))
      ((poissonMeasure (fittedMean cluster length counts i)).map
        (poissonUpperTail (fittedMean cluster length counts i))) Ps) ∧
    ((∀ (values : I → ℝ) threshold, empiricalCDF values threshold =
      (∑ i, if values i ≤ threshold then (1 : ℝ) else 0) / Fintype.card I) ∧
      (∀ (values : Fin R × I → ℝ) threshold, empiricalCDF values threshold =
        (∑ r : Fin R, ∑ i, if values (r, i) ≤ threshold then (1 : ℝ) else 0) /
          ((R : ℝ) * Fintype.card I))) ∧
    (∀ ω threshold,
      0 < empiricalCDF (fun i => poissonUpperTail (fittedMean cluster length counts i) (counts i))
        threshold →
      fdrEstimate (fun i => poissonUpperTail (fittedMean cluster length counts i) (counts i))
        (fun ri : Fin R × I =>
          poissonUpperTail (fittedMean cluster length counts ri.2) (Y ri.1 ri.2 ω)) threshold =
      empiricalCDF (fun ri : Fin R × I =>
        poissonUpperTail (fittedMean cluster length counts ri.2) (Y ri.1 ri.2 ω)) threshold /
      empiricalCDF (fun i => poissonUpperTail (fittedMean cluster length counts i) (counts i))
        threshold)

end WantedExt.Biology.PoissonExcessMutationWanted
