/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import MathlibExt.Probability.Statistics.BetaUniformMixture
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Beta-uniform mixture log-likelihood-ratio scores of interaction-network nodes

Dittrich et al. (2008) score the nodes (genes) of a protein–protein interaction network from
several P-values per gene, then search for a connected subnetwork of maximal total score.

* **Aggregation.** A gene `v` with `obs v` observed P-values (missing tests are left out, so
  `obs v` counts the observed ones) is summarized by the distribution function of the
  `(rank + 1)`-th order statistic of `obs v` uniform variables, evaluated at its
  `(rank + 1)`-th smallest observed P-value (`ProbabilityTheory.orderStatisticPValue`).
* **Node score.** The aggregated P-value `x` of a node gets the adjusted log-likelihood-ratio
  score `S(x) = (a - 1)(log x - log τ)` of a fitted beta-uniform mixture with shape parameter `a`
  and threshold `τ` (`MathlibExt.Probability.Statistics.BetaUniformMixture.bumScore`).
* **Subnetwork score.** A set `U` of nodes scores `∑_{v ∈ U} S(x_v)`.

## Main definitions

* `GeneTests V`: for each gene of `V` the number of observed P-values, and the common rank of the
  order statistic used for aggregation.
* `GeneTests.aggregatedPValue`, `GeneTests.nodeScore`, `GeneTests.subnetworkScore`.

## Main results

* `GeneTests.nodeScore_pos_iff`, `GeneTests.nodeScore_neg_iff`: for `a < 1` a node with
  aggregated P-value `x > 0` scores positively exactly when `x < τ`, and negatively exactly when
  `x > τ`.
* `GeneTests.subnetworkScore_union`: the score is additive over disjoint node sets.
* `GeneTests.integral_nodeScore`: if the P-values of a gene are independent and uniform on
  `[0, 1]`, its expected node score is `(1 - a)(1 + log τ)`.
* `GeneTests.integral_subnetworkScore`: under the same hypotheses for every gene, the expected
  score of a node set `U` is `|U| (1 - a)(1 + log τ)`, linear in its size.
* `GeneTests.integral_subnetworkScore_lt`: for `a < 1` and `0 < τ < e⁻¹` the expected score
  strictly decreases with the size of the node set.

## References

* M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar and T. Müller, *Identifying functional
  modules in protein–protein interaction networks: an integrated exact approach*,
  Bioinformatics 24 (2008), i223–i231, doi:10.1093/bioinformatics/btn161, Section 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open MathlibExt.Probability.Statistics.BetaUniformMixture

namespace Domains.Biology.Omics.InteractionModuleScore

/-- **Observed tests of the genes of a network.** For a type `V` of genes (network nodes), the
number `obs v` of observed P-values of each gene `v` (missing tests are not counted) and a
`0`-based rank `rank` with `rank < obs v` for every gene; a gene is aggregated by its
`(rank + 1)`-th smallest observed P-value.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (the ith
order statistic of the P-values of each node, with n corrected for missing P-values). -/
structure GeneTests (V : Type*) where
  /-- The number of observed P-values of each gene. -/
  obs : V → ℕ
  /-- The `0`-based rank of the order statistic used to aggregate the P-values of a gene. -/
  rank : ℕ
  /-- Every gene has more than `rank` observed P-values. -/
  rank_lt_obs : ∀ v, rank < obs v

namespace GeneTests

variable {V : Type*} (T : GeneTests V)

/-- **Aggregated P-value of a gene.** For observed P-values `p v : Fin (T.obs v) → ℝ` of each
gene `v`, `orderStatisticPValue (p v) ⟨T.rank, _⟩`: the binomial upper tail
`binomTail (T.obs v) (T.rank + 1)` at the `(T.rank + 1)`-th smallest observed P-value of `v`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (each gene
is assigned an overall P-value given by the ith order statistic, Eq. (2)). -/
noncomputable def aggregatedPValue (p : (v : V) → Fin (T.obs v) → ℝ) (v : V) : ℝ :=
  orderStatisticPValue (p v) ⟨T.rank, T.rank_lt_obs v⟩

/-- **Node score.** For a shape parameter `a`, a threshold `τ` and observed P-values `p`, the
score `bumScore a τ x = (a - 1)(log x - log τ)` of the aggregated P-value
`x = T.aggregatedPValue p v` of gene `v`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2, Eq. (3)
(the adjusted log likelihood ratio score of the aggregated P-values). -/
noncomputable def nodeScore (a τ : ℝ) (p : (v : V) → Fin (T.obs v) → ℝ) (v : V) : ℝ :=
  bumScore a τ (T.aggregatedPValue p v)

/-- **Subnetwork score.** For a finite set `U` of genes, `∑_{v ∈ U} T.nodeScore a τ p v`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
subnetwork score is the sum over all protein scores of the subnetwork). -/
noncomputable def subnetworkScore (a τ : ℝ) (p : (v : V) → Fin (T.obs v) → ℝ) (U : Finset V) :
    ℝ :=
  ∑ v ∈ U, T.nodeScore a τ p v

/-- **Positively scoring nodes.** For `a < 1`, `0 < τ`, observed P-values `p` and a gene `v`
whose aggregated P-value is positive, `0 < T.nodeScore a τ p v` iff the aggregated P-value is
smaller than `τ`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after
Eq. (3): P-values smaller than the threshold score positively). -/
theorem nodeScore_pos_iff {a τ : ℝ} (ha : a < 1) (hτ : 0 < τ)
    {p : (v : V) → Fin (T.obs v) → ℝ} {v : V} (hp : 0 < T.aggregatedPValue p v) :
    0 < T.nodeScore a τ p v ↔ T.aggregatedPValue p v < τ :=
  bumScore_pos_iff ha hp hτ

/-- **Negatively scoring nodes.** For `a < 1`, `0 < τ`, observed P-values `p` and a gene `v`
whose aggregated P-value is positive, `T.nodeScore a τ p v < 0` iff the aggregated P-value is
larger than `τ`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (after
Eq. (3): P-values larger than the threshold are assigned negative scores). -/
theorem nodeScore_neg_iff {a τ : ℝ} (ha : a < 1) (hτ : 0 < τ)
    {p : (v : V) → Fin (T.obs v) → ℝ} {v : V} (hp : 0 < T.aggregatedPValue p v) :
    T.nodeScore a τ p v < 0 ↔ τ < T.aggregatedPValue p v :=
  bumScore_neg_iff ha hp hτ

/-- **The subnetwork score is additive.** For disjoint finite sets `U` and `U'` of genes,
`T.subnetworkScore a τ p (U ∪ U') = T.subnetworkScore a τ p U + T.subnetworkScore a τ p U'`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (the
subnetwork score as a sum of node scores). -/
theorem subnetworkScore_union [DecidableEq V] (a τ : ℝ) (p : (v : V) → Fin (T.obs v) → ℝ)
    {U U' : Finset V} (h : Disjoint U U') :
    T.subnetworkScore a τ p (U ∪ U') = T.subnetworkScore a τ p U + T.subnetworkScore a τ p U' :=
  sum_union h

/-- `bumScore a τ` is integrable for the uniform law on `[0, 1]`. -/
private theorem integrable_bumScore_uniform (a τ : ℝ) :
    Integrable (bumScore a τ) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hi : IntervalIntegrable (bumScore a τ) volume 0 1 := by
    unfold bumScore
    exact (intervalIntegral.intervalIntegrable_log'.sub intervalIntegrable_const).const_mul _
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hi

/-- The uniform law on `[0, 1]` integrates `bumScore a τ` to `(1 - a)(1 + log τ)`. -/
private theorem integral_bumScore_uniform (a τ : ℝ) :
    ∫ x, bumScore a τ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      (1 - a) * (1 + Real.log τ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_bumScore]

/-- **Expected node score under the null hypothesis.** Let `X v j` (for genes `v` and
`j < T.obs v`) be real random variables on a measure space `(Ω, μ)`, and let `v` be a gene whose
P-values `X v 0, …, X v (T.obs v - 1)` are measurable, mutually independent, and each have the
uniform law `volume.restrict [0, 1]`. Then for every shape parameter `a` and threshold `τ`, the
expected node score of `v` is `(1 - a)(1 + log τ)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Sections 3.1.1–3.1.2
(P-values are uniform under the null hypothesis, and the expectation of the network score
scales linearly with network size). -/
theorem integral_nodeScore {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : (v : V) → Fin (T.obs v) → Ω → ℝ} {v : V} (hX : ∀ j, Measurable (X v j))
    (hind : iIndepFun (X v) μ) (hlaw : ∀ j, μ.map (X v j) = volume.restrict (Set.Icc 0 1))
    (a τ : ℝ) :
    ∫ ω, T.nodeScore a τ (fun w j => X w j ω) v ∂μ = (1 - a) * (1 + Real.log τ) := by
  have hL := hasLaw_orderStatisticPValue hX hind hlaw ⟨T.rank, T.rank_lt_obs v⟩
  have hf : AEStronglyMeasurable (bumScore a τ) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_bumScore_uniform a τ).aestronglyMeasurable
  rw [← integral_bumScore_uniform a τ, ← hL.integral_comp hf]
  rfl

/-- **Expected subnetwork score under the null hypothesis.** Let `X v j` (for genes `v` and
`j < T.obs v`) be real random variables on a measure space `(Ω, μ)` such that, for every gene `v`,
the P-values `X v 0, …, X v (T.obs v - 1)` are measurable, mutually independent, and each have
the uniform law `volume.restrict [0, 1]`. Then for every shape parameter `a`, threshold `τ` and
finite set `U` of genes, the expected subnetwork score of `U` is `|U| (1 - a)(1 + log τ)`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (under the
null hypothesis the expectation of the network score scales linearly with network size). -/
theorem integral_subnetworkScore {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : (v : V) → Fin (T.obs v) → Ω → ℝ} (hX : ∀ v j, Measurable (X v j))
    (hind : ∀ v, iIndepFun (X v) μ)
    (hlaw : ∀ v j, μ.map (X v j) = volume.restrict (Set.Icc 0 1)) (a τ : ℝ) (U : Finset V) :
    ∫ ω, T.subnetworkScore a τ (fun w j => X w j ω) U ∂μ =
      U.card * ((1 - a) * (1 + Real.log τ)) := by
  have hint : ∀ v ∈ U, Integrable (fun ω => T.nodeScore a τ (fun w j => X w j ω) v) μ :=
    fun v _ => (hasLaw_orderStatisticPValue (hX v) (hind v) (hlaw v)
      ⟨T.rank, T.rank_lt_obs v⟩).integrable_comp (integrable_bumScore_uniform a τ)
  simp only [subnetworkScore]
  rw [integral_finsetSum U hint]
  rw [sum_congr rfl fun v _ => T.integral_nodeScore (hX v) (hind v) (hlaw v) a τ, sum_const,
    nsmul_eq_mul]

/-- **Expected subnetwork scores decrease with size.** Under the hypotheses of
`integral_subnetworkScore` (for every gene, measurable, mutually independent P-values that are
uniform on `[0, 1]`), let `a < 1` and `0 < τ < e⁻¹`. Then for finite sets `U` and `U'` of genes
with `|U| < |U'|`, the expected subnetwork score of `U'` is strictly smaller than that of `U`.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.2 (an
appropriate choice of the FDR ensures a negative subnet score, which guarantees locality of the
solution, as for local sequence alignments). -/
theorem integral_subnetworkScore_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : (v : V) → Fin (T.obs v) → Ω → ℝ} (hX : ∀ v j, Measurable (X v j))
    (hind : ∀ v, iIndepFun (X v) μ)
    (hlaw : ∀ v j, μ.map (X v j) = volume.restrict (Set.Icc 0 1)) {a τ : ℝ} (ha : a < 1)
    (hτ₀ : 0 < τ) (hτ : τ < Real.exp (-1)) {U U' : Finset V} (hU : U.card < U'.card) :
    ∫ ω, T.subnetworkScore a τ (fun w j => X w j ω) U' ∂μ <
      ∫ ω, T.subnetworkScore a τ (fun w j => X w j ω) U ∂μ := by
  have hneg : (1 - a) * (1 + Real.log τ) < 0 := by
    rw [← integral_bumScore]
    exact (integral_bumScore_neg_iff ha hτ₀).2 hτ
  rw [T.integral_subnetworkScore hX hind hlaw, T.integral_subnetworkScore hX hind hlaw]
  have hc : (U.card : ℝ) < U'.card := by exact_mod_cast hU
  nlinarith

end GeneTests

end Domains.Biology.Omics.InteractionModuleScore
