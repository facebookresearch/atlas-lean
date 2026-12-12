/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.WeightedBonferroni

/-!
# FINDOR: p-value weights from stratified LD-score predictions

Kichaev, Bhatia, Loh et al. reweight the p-values of a genome-wide association study by what
stratified LD-score regression predicts each marker's association statistic to be. With
annotations $C$, their LD scores $\ell(j, C) = \sum_k a_{kC} r_{jk}^2$
(`MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore.annotLDScore`) and sample sizes
$N_j$, the regression predicts

$$\widehat{\chi^2_j} = N_j\sum_C \hat\tau_C\,\ell(j, C) + N_j\hat\alpha + 1,$$

the form its model gives (`…StratifiedLDScore.Model.integral_chiSq_of_annot`) with a
confounding term $\hat\alpha$ and the null expectation $1$. The markers are sorted by that
prediction into $B$ equal-size bins, the null and non-null proportions $\hat\pi_{0,b}$ and
$\hat\pi_{1,b}$ of each bin are estimated from its p-value histogram, and the bin weight

$$\hat w_b = \frac{\hat\pi_{1,b}/\hat\pi_{0,b}}
{\frac1B\sum_{b'} \hat\pi_{1,b'}/\hat\pi_{0,b'}}$$

has mean one over the bins. A marker in bin $b$ is declared significant when
$p_j \le \hat w_b\,\alpha/m$: the weighted Bonferroni rule
(`MathlibExt.Probability.Statistics.MultipleTesting.weightedBonferroniRejections`) with the
weight of a marker the weight of its bin.

This module defines those objects; `oddsRatio`, `binWeight` and `markerWeight` are the paper's
steps 2 and 3, and `rejections` its step 4. The facts about them, including the mean-one
normalization and the weighted-p-value form of the rule, are stated in
`WantedExt.Biology.StatisticalGenetics.FindorWeightsWanted`.

The estimates $\hat\tau$, $\hat\alpha$, $\hat\pi_0$ and $\hat\pi_1$ are taken as data here: the
paper obtains them by regression and from p-value histograms, and the definitions below do not
depend on how they were produced.

## Main definitions

* `predictedChiSq`: the predicted statistic $\widehat{\chi^2_j}$;
* `oddsRatio`: the ratio $\hat\pi_{1,b}/\hat\pi_{0,b}$ of a bin;
* `binWeight`: the normalized weight $\hat w_b$;
* `markerWeight`: the weight of a marker, the weight of the bin it falls in;
* `rejections`: the markers declared significant at level $\alpha$.

## References

* G. Kichaev, G. Bhatia, P.-R. Loh, S. Gazal, K. Burch, M. K. Freund, A. Schoech, B. Pasaniuc
  and A. L. Price, "Leveraging polygenic functional enrichment to improve GWAS power",
  *American Journal of Human Genetics* 104 (2019), 65–75,
  <https://doi.org/10.1016/j.ajhg.2018.11.008>, PMCID PMC6323418: Material and Methods,
  Equations 1–3 and the four steps of the procedure.
* H. K. Finucane, B. Bulik-Sullivan, A. Gusev et al., "Partitioning heritability by functional
  annotation using genome-wide association summary statistics", *Nature Genetics* 47 (2015),
  1228–1235, <https://doi.org/10.1038/ng.3404>: the stratified LD-score regression the
  prediction comes from.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.FindorWeights

open MathlibExt.Probability.Statistics.MultipleTesting

variable {m B : ℕ} {ι : Type*} [Fintype ι]

/-- **The predicted association statistic of a marker.**
$\widehat{\chi^2_j} = N_j\sum_C \hat\tau_C\,\ell(j, C) + N_j\hat\alpha + 1$, from the fitted
coefficients $\hat\tau$ of the annotations, the fitted confounding term $\hat\alpha$, the LD
scores $\ell$ of the marker and its sample size $N_j$.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equations 1 and 2 (step 1 of the procedure). -/
noncomputable def predictedChiSq (N : Fin m → ℝ) (ldscore : Fin m → ι → ℝ) (τ : ι → ℝ)
    (α : ℝ) (j : Fin m) : ℝ :=
  N j * ∑ C, τ C * ldscore j C + N j * α + 1

/-- **The odds ratio of a bin.** The estimated ratio $\hat\pi_{1,b}/\hat\pi_{0,b}$ of non-null
to null markers in the bin.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equation 3 (its numerator, from step 2's estimates). -/
noncomputable def oddsRatio (π₀ π₁ : Fin B → ℝ) (b : Fin B) : ℝ := π₁ b / π₀ b

/-- **The weight of a bin.** The odds ratio of the bin divided by the mean odds ratio over the
$B$ bins, so that the weights have mean one.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equation 3 (step 3). -/
noncomputable def binWeight (π₀ π₁ : Fin B → ℝ) (b : Fin B) : ℝ :=
  oddsRatio π₀ π₁ b / ((B : ℝ)⁻¹ * ∑ b', oddsRatio π₀ π₁ b')

/-- **The weight of a marker.** The weight of the bin the marker falls in, for an assignment
`bin` of the markers to bins; the paper sorts the markers by their predicted statistic into
$B$ equal-size bins.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, steps 2 and 3 (the markers are binned by the prediction and weighted by bin). -/
noncomputable def markerWeight (π₀ π₁ : Fin B → ℝ) (bin : Fin m → Fin B) (j : Fin m) : ℝ :=
  binWeight π₀ π₁ (bin j)

/-- **A binning by the predicted statistic.** The assignment `bin` sorts the markers by their
predicted statistic: a marker with a smaller prediction never falls in a later bin, and the
bins have equal size `m / B`.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, step 2 ("stratify SNPs into 100 equally sized bins" by the predicted statistic). The
equality of the bin sizes is the page's idealization of the paper's evenly sized bins, which
in practice differ by at most one marker; it forces `B` to divide `m`. -/
def IsPredictionBinning (pred : Fin m → ℝ) (bin : Fin m → Fin B) : Prop :=
  (∀ j k, pred j < pred k → bin j ≤ bin k) ∧
    ∀ b : Fin B, (Finset.univ.filter fun j => bin j = b).card * B = m

/-- **The markers declared significant.** At level $\alpha$ with $m$ markers, the markers $j$
with $p_j \le \hat w_{b(j)}\,\alpha/m$: the weighted Bonferroni rejection set for the marker
weights.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, step 4 (the reweighted p-values against the genome-wide threshold). -/
noncomputable def rejections (α : ℝ) (π₀ π₁ : Fin B → ℝ) (bin : Fin m → Fin B)
    (p : Fin m → ℝ) : Finset (Fin m) :=
  weightedBonferroniRejections α (markerWeight π₀ π₁ bin) p

end Domains.Biology.StatisticalGenetics.FindorWeights
