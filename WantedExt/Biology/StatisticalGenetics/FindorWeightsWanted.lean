/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FindorWeights
public import Domains.Biology.StatisticalGenetics.StratifiedLDScore

/-!
# The FINDOR weights and the rule they feed

The FINDOR procedure of Kichaev, Bhatia, Loh et al. is defined in
`Domains.Biology.StatisticalGenetics.FindorWeights`. This module states what its construction
delivers: the bin weights have mean one over the bins (an empty sum of odds ratios being
excluded, which already rules out the case of no bins), the predicted statistic of a marker is
what stratified LD-score regression gives, a marker is declared significant exactly when its
reweighted p-value falls below the genome-wide threshold (with a marker of weight zero never
declared significant), and markers in a bin of larger odds ratio carry the larger weight.

The source does not claim that the procedure controls the family-wise error rate: its weights
are estimated from the same association statistics as the p-values, so the fixed-weight theorem
(`MathlibExt.Probability.Statistics.MultipleTesting.weightedBonferroniRejections_spec`) does not
apply to them, and the paper argues calibration empirically instead. Nothing here states such
control.

## References

* G. Kichaev, G. Bhatia, P.-R. Loh, S. Gazal, K. Burch, M. K. Freund, A. Schoech, B. Pasaniuc
  and A. L. Price, "Leveraging polygenic functional enrichment to improve GWAS power",
  *American Journal of Human Genetics* 104 (2019), 65–75,
  <https://doi.org/10.1016/j.ajhg.2018.11.008>, PMCID PMC6323418: Material and Methods,
  Equations 1–3 and the four steps of the procedure.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.FindorWeightsWanted

open MathlibExt.Probability.Statistics.MultipleTesting
open Domains.Biology.StatisticalGenetics.FindorWeights

variable {m B : ℕ} {ι : Type*} [Fintype ι]

/-- **The bin weights have mean one** (Kichaev, Bhatia, Loh et al., Equation 3). When the
bins' odds ratios do not sum to zero and there is at least one bin, the weights
$\hat w_b$ average to one over the $B$ bins, which is the normalization the weighted Bonferroni
rule asks of its weights.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equation 3 ("such that the mean weight is 1"). -/
theorem_wanted sum_binWeight (π₀ π₁ : Fin B → ℝ) (hsum : ∑ b, oddsRatio π₀ π₁ b ≠ 0) :
    (B : ℝ)⁻¹ * ∑ b, binWeight π₀ π₁ b = 1

/-- **The marker weights have mean one** (Kichaev, Bhatia, Loh et al., Equation 3 with the
equal-size bins of step 2). With the markers split into equal-size bins, averaging the marker
weights over the markers gives the same mean one, so the weights satisfy the hypothesis
$\sum_j w_j \le m$ of the weighted Bonferroni bound.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, steps 2 and 3 (equally sized bins and mean-one weights). -/
theorem_wanted sum_markerWeight (π₀ π₁ : Fin B → ℝ) (pred : Fin m → ℝ) (bin : Fin m → Fin B)
    (hbin : IsPredictionBinning pred bin) (hsum : ∑ b, oddsRatio π₀ π₁ b ≠ 0) :
    ∑ j, markerWeight π₀ π₁ bin j = m

/-- **The predicted statistic is the regression's expectation** (Kichaev, Bhatia, Loh et al.,
Equations 1 and 2). For a stratified LD-score model whose per-marker variances are linear in
the annotations with coefficients $\tau$, a standardized genotype matrix and a common sample
size $N \ne 0$, the expected association statistic of a marker is
$N\sum_C \tau_C \ell(j, C) + \sigma_e^2$; so the predicted statistic, evaluated at the model's
own coefficients $\tau$ and at the confounding term $\alpha = (\sigma_e^2 - 1)/N$, is exactly
that expectation. The statement says nothing about the coefficients the procedure fits: with
$\hat\tau$ and $\hat\alpha$ in their place the prediction equals the expectation when the fit
is exact.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equations 1 and 2, read with the stratified LD-score regression of Finucane et al.
2015 as the repository states it. -/
theorem_wanted predictedChiSq_eq_integral_chiSq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {N M : ℕ}
    (D : MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore.Model μ N M)
    (X : Matrix (Fin N) (Fin M) ℝ) (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ k, D.sigma2 k = ∑ C, τ C * a k C) (hN : N ≠ 0)
    (hX : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized X)
    (j : Fin M) :
    predictedChiSq (fun _ => (N : ℝ))
        (fun j C => MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore.annotLDScore X a j C)
        τ ((D.sigmaE2 - 1) / N) j =
      ∫ ω, D.chiSq X j ω ∂μ

/-- **The rejection rule in reweighted form** (Kichaev, Bhatia, Loh et al., step 4). A marker
whose bin has positive weight is declared significant exactly when its reweighted p-value
$p_j/\hat w_{b(j)}$ is at most the genome-wide threshold $\alpha/m$; a marker whose bin has
weight zero is declared significant only if its p-value is at most zero, so never for a
positive p-value.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, step 4 (the reweighted p-values against $\alpha/m$). -/
theorem_wanted mem_rejections_iff (α : ℝ) (π₀ π₁ : Fin B → ℝ) (bin : Fin m → Fin B)
    (p : Fin m → ℝ) (j : Fin m) :
    (0 < markerWeight π₀ π₁ bin j →
        (j ∈ rejections α π₀ π₁ bin p ↔ p j / markerWeight π₀ π₁ bin j ≤ α / m)) ∧
      (markerWeight π₀ π₁ bin j = 0 → (j ∈ rejections α π₀ π₁ bin p ↔ p j ≤ 0))

/-- **Equal weights give the Bonferroni procedure** (Kichaev, Bhatia, Loh et al., step 3, the
unweighted case). If every bin has the same odds ratio, which is nonzero, every weight is one
and the rule is the ordinary Bonferroni rule at level $\alpha$.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equation 3, with the unweighted comparison the paper makes throughout. -/
theorem_wanted rejections_of_constant (α : ℝ) (π₀ π₁ : Fin B → ℝ) (bin : Fin m → Fin B)
    (p : Fin m → ℝ) (c : ℝ) (hc : c ≠ 0) (hconst : ∀ b, oddsRatio π₀ π₁ b = c) :
    rejections α π₀ π₁ bin p = bonferroniRejections α p

/-- **Bins of larger odds ratio carry larger weights** (Kichaev, Bhatia, Loh et al., step 3).
When the mean odds ratio is positive, the weight is increasing in the bin's odds ratio: a
marker in a bin with more non-nulls relative to nulls gets the larger weight, hence the more
lenient threshold.

Source: G. Kichaev, G. Bhatia, P.-R. Loh et al., "Leveraging polygenic functional enrichment to
improve GWAS power", *American Journal of Human Genetics* 104 (2019), 65–75, Material and
Methods, Equation 3 and the discussion of why enriched bins gain power. -/
theorem_wanted binWeight_le_binWeight (π₀ π₁ : Fin B → ℝ)
    (hsum : 0 < ∑ b, oddsRatio π₀ π₁ b) (b b' : Fin B)
    (h : oddsRatio π₀ π₁ b ≤ oddsRatio π₀ π₁ b') :
    binWeight π₀ π₁ b ≤ binWeight π₀ π₁ b'

end WantedExt.Biology.StatisticalGenetics.FindorWeightsWanted
