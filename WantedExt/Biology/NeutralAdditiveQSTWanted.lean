/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Domains.Biology.StatisticalGenetics.FisherMultilocus
public import Mathlib.Probability.Moments.Variance

/-! # Quantitative-trait differentiation under neutral drift -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open Domains.Biology.StatisticalGenetics.FisherMultilocus

namespace WantedExt.Biology.NeutralAdditiveQSTWanted

/-- `qST vB vW` is `some (vB / (vB + 2 * vW))`, the quantitative-trait differentiation of an
among-population variance `vB` and a within-population variance `vW`, and `none` when `vB + 2 * vW =
0`. -/
noncomputable def qST (vB vW : ℝ) : Option ℝ :=
  if vB + 2 * vW = 0 then none else some (vB / (vB + 2 * vW))

/-- **Neutral additive traits have `Q_ST = F_ST`.** For finitely many diploid biallelic loci,
reference-allele frequencies drift independently with ancestral means `pBar` and variances
`fST * pBar * (1 - pBar)`, for one common `0 ≤ fST < 1`. Frequencies are measurable and lie
in `[0, 1]`, so their moments exist. The product genotype weights in `multiMean` and
`multiAddVar` encode Hardy–Weinberg proportions (the product law of
`MathlibExt.Biology.PopulationGenetics.HardyWeinberg.offspring_apply`) and linkage equilibrium.
The summed locus values `biallelicValue (a l) 0` exclude dominance and epistasis: their values
`-a l, 0, a l` differ from the per-copy scale `0, a l, 2 * a l` by a constant.

With `ancestralVariance = ∑ l, 4 * a l ^ 2 * pBar l * (1 - pBar l)`, the among-population variance
`vB` and expected within-population additive variance `vW`
satisfy `vB = fST * ancestralVariance` and `2 * vW = (1 - fST) * ancestralVariance`.
Positive ancestral variance is equivalent to a segregating ancestral locus with nonzero
effect. In that case their denominator equals the positive ancestral variance and
`qST vB vW = some fST`. If the ancestral variance is zero, both variances vanish and
`qST vB vW = none`.

Sources: N. A. Rosenberg, M. D. Edge, J. K. Pritchard and M. W. Feldman,
*Interpreting polygenic scores, polygenic adaptation, and human phenotypic differences*,
Evol. Med. Public Health 2019, 26–34, section “Polygenic adaptation: the null expectation”,
https://doi.org/10.1093/emph/eoy036; R. Lande, *Neutral theory of quantitative genetic
variance in an island model with local extinction and colonization*, Evolution 46 (1992),
381–389, https://doi.org/10.1111/j.1558-5646.1992.tb02046.x; M. C. Whitlock,
*Neutral additive genetic variance in a metapopulation*, Genet. Res. 74 (1999), 215–221,
https://doi.org/10.1017/S0016672399004127. -/
public theorem_wanted qST_eq_fST {L Ω : Type*} [Fintype L] [DecidableEq L]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a pBar : L → ℝ) (p : L → Ω → ℝ) (fST : ℝ)
    (hMeasurable : ∀ l, Measurable (p l))
    (hFrequency : ∀ l ω, p l ω ∈ Set.Icc (0 : ℝ) 1)
    (hAncestral : ∀ l, pBar l ∈ Set.Icc (0 : ℝ) 1)
    (hIndependent : iIndepFun p μ)
    (hMean : ∀ l, (∫ ω, p l ω ∂μ) = pBar l)
    (hVariance : ∀ l, variance (p l) μ = fST * pBar l * (1 - pBar l))
    (hFST : fST ∈ Set.Ico (0 : ℝ) 1) :
    let freq := fun ω l => biallelicFreq (p l ω)
    let value := fun l => biallelicValue (a l) 0
    let vB := variance (fun ω => multiMean (freq ω) value) μ
    let vW := ∫ ω, multiAddVar (freq ω) value ∂μ
    let ancestralVariance := ∑ l, 4 * a l ^ 2 * pBar l * (1 - pBar l)
    vB = fST * ancestralVariance ∧
      2 * vW = (1 - fST) * ancestralVariance ∧
      (0 < ancestralVariance ↔ ∃ l, a l ≠ 0 ∧ 0 < pBar l ∧ pBar l < 1) ∧
      (0 < ancestralVariance →
        vB + 2 * vW = ancestralVariance ∧ 0 < vB + 2 * vW ∧
          qST vB vW = some fST) ∧
      (ancestralVariance = 0 → vB = 0 ∧ vW = 0 ∧ qST vB vW = none)

end WantedExt.Biology.NeutralAdditiveQSTWanted
