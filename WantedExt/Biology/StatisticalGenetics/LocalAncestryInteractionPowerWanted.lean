/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import MathlibExt.Probability.Statistics.LikelihoodRatioLocalPower
public import MathlibExt.Probability.Statistics.LikelihoodRatioTests
public import Mathlib.Probability.Moments.Variance

/-!
# Power of local-ancestry interaction tests

This module specifies the large-sample power calculation of Aschard, Gusev, Brown and Pasaniuc
(2015) for sequence, local-ancestry and tag-SNP interaction tests. It starts from the
standard-normal
null limits of the signed one-degree-of-freedom Wald statistics—the conclusion supplied by the
repository's general Wald theorem under its regularity conditions—and states the noncentral
chi-square limits under local alternatives.

The source's equations (6) and (7) require the correlations with the tested products to factor
through the causal interaction. Because its regression description does not by itself imply those
factorizations, they are explicit hypotheses here rather than consequences of an unconstrained
residual term.

## Main result

* `localAncestryInteraction_power`: central chi-square null limits, noncentral chi-square
  local-power
  limits with the source's three noncentralities, and limiting rejection probabilities at the three
  pairwise Bonferroni levels.

## Reference

H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect gene-gene
interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods, equations (1)--(8),
<https://doi.org/10.1186/s12863-015-0283-z>.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LocalAncestryInteractionPowerWanted

open Filter MeasureTheory ProbabilityTheory Set Topology

/-- Population Pearson correlation of two real random variables. Division by a zero variance is
read as zero, following Lean's totalized division. -/
noncomputable def pearsonCorrelation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  cov[X, Y; P] / Real.sqrt (Var[X; P] * Var[Y; P])

/-- The source's sequence-test noncentrality at sample size `N`:
`S_S = N ρ²(Y, G₁ G₂)` (Aschard et al. 2015, equation (5)). -/
noncomputable def sequenceNoncentrality {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (Y G₁ G₂ : Ω → ℝ) : ℝ :=
  N * pearsonCorrelation P Y (fun ω => G₁ ω * G₂ ω) ^ 2

/-- The source's local-ancestry-test noncentrality:
`S_L = S_S ρ²(G₁ G₂, L₁ L₂)` (Aschard et al. 2015, equation (6)). -/
noncomputable def localAncestryNoncentrality {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (Y G₁ G₂ : Ω → ℝ) (L₁ L₂ : Ω → Fin 3) : ℝ :=
  sequenceNoncentrality P N Y G₁ G₂ *
    pearsonCorrelation P (fun ω => G₁ ω * G₂ ω)
      (fun ω => (L₁ ω : ℝ) * (L₂ ω : ℝ)) ^ 2

/-- The source's tag-SNP-test noncentrality:
`S_G = S_S ρ²(G₁ G₂, G₁* G₂*)` (Aschard et al. 2015, equation (7)). -/
noncomputable def tagSNPNoncentrality {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (Y G₁ G₂ G₁tag G₂tag : Ω → ℝ) : ℝ :=
  sequenceNoncentrality P N Y G₁ G₂ *
    pearsonCorrelation P (fun ω => G₁ ω * G₂ ω)
      (fun ω => G₁tag ω * G₂tag ω) ^ 2

/-- Bonferroni level for testing every unordered pair among `n` predictors:
`α / choose n 2`. For fewer than two predictors, totalized division gives zero. -/
noncomputable def pairwiseBonferroniLevel (α : ℝ) (n : ℕ) : ℝ :=
  α / (Nat.choose n 2 : ℝ)

/-- The central chi-square probability law with one degree of freedom. -/
noncomputable def centralChiSquareOne : ProbabilityMeasure ℝ :=
  ⟨chiSquareMeasure 1, isProbabilityMeasure_chiSquareMeasure one_pos⟩

/-- The one-degree-of-freedom noncentral chi-square law with noncentrality `S`, represented as the
law of `(Z + √S)²` for `Z ~ N(0,1)`. The statistical interpretation uses `S ≥ 0`; for a negative
input `Real.sqrt` is totalized to zero. -/
noncomputable def noncentralChiSquareOne (S : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(gaussianReal (Real.sqrt S) 1).map (fun z : ℝ => z ^ 2), inferInstance⟩

/-- Rejection probability under the one-degree-of-freedom noncentral chi-square law at the central
chi-square upper critical value for level `α`. -/
noncomputable def interactionPower (S α : ℝ) : ℝ :=
  (noncentralChiSquareOne S : Measure ℝ).real (Ioi (chiSquareCriticalValue 1 α))

/-- **Power of local-ancestry and SNP interaction Wald tests** (Aschard et al. 2015,
equations (5)--(8)). For an asymptotic sequence of studies, let `sampleSize n` be the number of
individuals, `Y n` the quantitative trait, `G₁ n`, `G₂ n` the standardized causal genotypes,
`L₁ n`, `L₂ n : Fin 3` the local-ancestry dosages, and `G₁tag n`, `G₂tag n` the tag SNPs. The causal
loci are unlinked in the source's model; the consequences needed for the power calculation are
stated directly as the two correlation factorizations

`ρ(Y, L₁L₂) = ρ(Y, G₁G₂) ρ(G₁G₂, L₁L₂)` and
`ρ(Y, G₁tag G₂tag) = ρ(Y, G₁G₂) ρ(G₁G₂, G₁tag G₂tag)`.

Let `Zseq₀`, `Zlocal₀`, and `Ztag₀` be the centered signed Wald statistics for the interaction
coefficients in the sequence, local-ancestry, and tag-SNP regressions. Assume their null limits are
standard normal. This is the signed-statistic form of the existing one-parameter Wald theorem
`LikelihoodRatioTests.tendstoInDistribution_waldStatistic`; squaring gives the three central
`χ²₁` null limits below.

Along local alternatives, add the usual Wald mean shifts `√N ρ(Y, tested product)`. Suppose the
source's noncentralities converge:

* `N ρ²(Y, G₁G₂) → S_S`;
* `N ρ²(Y, G₁G₂) ρ²(G₁G₂, L₁L₂) → S_L`;
* `N ρ²(Y, G₁G₂) ρ²(G₁G₂, G₁tag G₂tag) → S_G`.

Then the squared shifted Wald statistics converge to noncentral `χ²₁` laws with noncentralities
`S_S`, `S_L`, and `S_G`. Their rejection probabilities converge to
`1 - F(chiSquareCriticalValue 1 a | 1, S)`. The levels `a` are the pairwise Bonferroni levels
`α / choose nS 2`, `α / choose nL 2`, and `α / choose nG 2`. The intended regime has
`0 < α < 1` and at least two predictors of each kind; totalized division defines the formulas
outside it.

Source: H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect
gene-gene interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods, equations
(3)--(8), <https://doi.org/10.1186/s12863-015-0283-z>. -/
public theorem_wanted localAncestryInteraction_power {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (sampleSize : ℕ → ℕ)
    (Y G₁ G₂ G₁tag G₂tag : ℕ → Ω → ℝ) (L₁ L₂ : ℕ → Ω → Fin 3)
    (Zseq₀ Zlocal₀ Ztag₀ : ℕ → Ω → ℝ)
    (hZseq₀ : TendstoInDistribution Zseq₀ atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1))
    (hZlocal₀ : TendstoInDistribution Zlocal₀ atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 1))
    (hZtag₀ : TendstoInDistribution Ztag₀ atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1))
    (hfactorLocal : ∀ n,
      pearsonCorrelation P (Y n) (fun ω => (L₁ n ω : ℝ) * (L₂ n ω : ℝ)) =
        pearsonCorrelation P (Y n) (fun ω => G₁ n ω * G₂ n ω) *
          pearsonCorrelation P (fun ω => G₁ n ω * G₂ n ω)
            (fun ω => (L₁ n ω : ℝ) * (L₂ n ω : ℝ)))
    (hfactorTag : ∀ n,
      pearsonCorrelation P (Y n) (fun ω => G₁tag n ω * G₂tag n ω) =
        pearsonCorrelation P (Y n) (fun ω => G₁ n ω * G₂ n ω) *
          pearsonCorrelation P (fun ω => G₁ n ω * G₂ n ω)
            (fun ω => G₁tag n ω * G₂tag n ω))
    (SS SL SG : ℝ)
    (hSS : Tendsto
      (fun n => sequenceNoncentrality P (sampleSize n) (Y n) (G₁ n) (G₂ n))
      atTop (𝓝 SS))
    (hSL : Tendsto
      (fun n => localAncestryNoncentrality P (sampleSize n) (Y n) (G₁ n) (G₂ n) (L₁ n) (L₂ n))
      atTop (𝓝 SL))
    (hSG : Tendsto
      (fun n => tagSNPNoncentrality P (sampleSize n) (Y n) (G₁ n) (G₂ n)
        (G₁tag n) (G₂tag n))
      atTop (𝓝 SG))
    (nS nL nG : ℕ) (α : ℝ) :
    let shiftSeq := fun n => Real.sqrt (sampleSize n) *
      pearsonCorrelation P (Y n) (fun ω => G₁ n ω * G₂ n ω)
    let shiftLocal := fun n => Real.sqrt (sampleSize n) *
      pearsonCorrelation P (Y n) (fun ω => (L₁ n ω : ℝ) * (L₂ n ω : ℝ))
    let shiftTag := fun n => Real.sqrt (sampleSize n) *
      pearsonCorrelation P (Y n) (fun ω => G₁tag n ω * G₂tag n ω)
    let Wseq₀ := fun n ω => Zseq₀ n ω ^ 2
    let Wlocal₀ := fun n ω => Zlocal₀ n ω ^ 2
    let Wtag₀ := fun n ω => Ztag₀ n ω ^ 2
    let Wseq := fun n ω => (Zseq₀ n ω + shiftSeq n) ^ 2
    let Wlocal := fun n ω => (Zlocal₀ n ω + shiftLocal n) ^ 2
    let Wtag := fun n ω => (Ztag₀ n ω + shiftTag n) ^ 2
    let αS := pairwiseBonferroniLevel α nS
    let αL := pairwiseBonferroniLevel α nL
    let αG := pairwiseBonferroniLevel α nG
    TendstoInDistribution Wseq₀ atTop (id : ℝ → ℝ) (fun _ => P)
        (centralChiSquareOne : Measure ℝ) ∧
      TendstoInDistribution Wlocal₀ atTop (id : ℝ → ℝ) (fun _ => P)
        (centralChiSquareOne : Measure ℝ) ∧
      TendstoInDistribution Wtag₀ atTop (id : ℝ → ℝ) (fun _ => P)
        (centralChiSquareOne : Measure ℝ) ∧
      TendstoInDistribution Wseq atTop (id : ℝ → ℝ) (fun _ => P)
        (noncentralChiSquareOne SS : Measure ℝ) ∧
      TendstoInDistribution Wlocal atTop (id : ℝ → ℝ) (fun _ => P)
        (noncentralChiSquareOne SL : Measure ℝ) ∧
      TendstoInDistribution Wtag atTop (id : ℝ → ℝ) (fun _ => P)
        (noncentralChiSquareOne SG : Measure ℝ) ∧
      Tendsto (fun n => P.real {ω | chiSquareCriticalValue 1 αS < Wseq n ω})
        atTop (𝓝 (interactionPower SS αS)) ∧
      Tendsto (fun n => P.real {ω | chiSquareCriticalValue 1 αL < Wlocal n ω})
        atTop (𝓝 (interactionPower SL αL)) ∧
      Tendsto (fun n => P.real {ω | chiSquareCriticalValue 1 αG < Wtag n ω})
        atTop (𝓝 (interactionPower SG αG))

end WantedExt.Biology.StatisticalGenetics.LocalAncestryInteractionPowerWanted
