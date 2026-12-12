/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.ChiSquareCriticalValue
public import Mathlib.Probability.Moments.Variance

/-!
# Power of local-ancestry interaction tests

This module specifies the single-causal-variant interaction model of Aschard, Gusev, Brown and
Pasaniuc (2015), its sequence, local-ancestry and tag-SNP noncentralities, and the corresponding
one-degree-of-freedom noncentral chi-square power calculations. Local ancestry at each locus is a
value of `Fin 3`, encoding zero, one or two chromosomes of the selected ancestry.

## Main definitions

* `SingleCausalInteractionModel`: the genotype and local-ancestry regressions for a quantitative
  trait, with independent standardized causal genotypes.
* `sequenceNoncentrality`, `localAncestryNoncentrality`, `tagSNPNoncentrality`: equations (5)--(7).
* `pairwiseBonferroniLevel`: the level after correcting all unordered pairs among `n` predictors.
* `noncentralChiSquareOne`, `interactionPower`: the one-degree-of-freedom alternative law and its
  upper-tail rejection probability.

## Main result

* `localAncestryInteraction_power`: the common central chi-square null and the noncentral
  chi-square power formula, at the three pairwise Bonferroni levels.

## Reference

H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect gene-gene
interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods, equations (1)--(8),
<https://doi.org/10.1186/s12863-015-0283-z>.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.LocalAncestryInteractionPowerWanted

open MeasureTheory ProbabilityTheory Set

/-- **Single-causal-variant local-ancestry interaction model.** On a probability space with two
unlinked standardized causal genotypes `G₁` and `G₂`, a quantitative trait has genotype regression

`Y = βG₁ G₁ + βG₂ G₂ + βintG G₁ G₂ + εG`.

The local ancestries `L₁` and `L₂` encode zero, one or two chromosomes of one of the two ancestral
populations, and the same trait has local-ancestry regression

`Y = βL₁ L₁ + βL₂ L₂ + βintL L₁ L₂ + εL`.

The tag SNPs `G₁tag`, `G₂tag` enter only through their product's correlation with `G₁ G₂`. The four
products and the trait are square-integrable, so every correlation used below is a population
Pearson correlation. The residuals need not agree between the two regressions.

Source: Aschard, Gusev, Brown and Pasaniuc (2015), Methods, equations (3)--(4). -/
structure SingleCausalInteractionModel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] where
  G₁ : Ω → ℝ
  G₂ : Ω → ℝ
  L₁ : Ω → Fin 3
  L₂ : Ω → Fin 3
  G₁tag : Ω → ℝ
  G₂tag : Ω → ℝ
  Y : Ω → ℝ
  εG : Ω → ℝ
  εL : Ω → ℝ
  βG₁ : ℝ
  βG₂ : ℝ
  βintG : ℝ
  βL₁ : ℝ
  βL₂ : ℝ
  βintL : ℝ
  memLp_G₁ : MemLp G₁ 2 P
  memLp_G₂ : MemLp G₂ 2 P
  memLp_Y : MemLp Y 2 P
  memLp_causalInteraction : MemLp (fun ω => G₁ ω * G₂ ω) 2 P
  memLp_localAncestryInteraction : MemLp (fun ω => (L₁ ω : ℝ) * (L₂ ω : ℝ)) 2 P
  memLp_tagInteraction : MemLp (fun ω => G₁tag ω * G₂tag ω) 2 P
  mean_G₁ : (∫ ω, G₁ ω ∂P) = 0
  mean_G₂ : (∫ ω, G₂ ω ∂P) = 0
  variance_G₁ : Var[G₁; P] = 1
  variance_G₂ : Var[G₂; P] = 1
  unlinked : IndepFun G₁ G₂ P
  genotypeModel : ∀ ω, Y ω =
    βG₁ * G₁ ω + βG₂ * G₂ ω + βintG * G₁ ω * G₂ ω + εG ω
  localAncestryModel : ∀ ω, Y ω =
    βL₁ * (L₁ ω : ℝ) + βL₂ * (L₂ ω : ℝ) +
      βintL * (L₁ ω : ℝ) * (L₂ ω : ℝ) + εL ω

/-- Population Pearson correlation of two real random variables. Division by a zero variance is
read as zero, following Lean's totalized division. -/
noncomputable def pearsonCorrelation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  cov[X, Y; P] / Real.sqrt (Var[X; P] * Var[Y; P])

/-- Noncentrality of the sequence-based Wald test,
`S_S = N ρ²(Y, G₁ G₂)` (Aschard et al. 2015, equation (5)). -/
noncomputable def sequenceNoncentrality {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (Y G₁ G₂ : Ω → ℝ) : ℝ :=
  N * pearsonCorrelation P Y (fun ω => G₁ ω * G₂ ω) ^ 2

/-- Noncentrality of the local-ancestry interaction Wald test,
`S_L = S_S ρ²(G₁ G₂, L₁ L₂)` (Aschard et al. 2015, equation (6)). -/
noncomputable def localAncestryNoncentrality {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ) (Y G₁ G₂ : Ω → ℝ) (L₁ L₂ : Ω → Fin 3) : ℝ :=
  sequenceNoncentrality P N Y G₁ G₂ *
    pearsonCorrelation P (fun ω => G₁ ω * G₂ ω)
      (fun ω => (L₁ ω : ℝ) * (L₂ ω : ℝ)) ^ 2

/-- Noncentrality of the tag-SNP interaction Wald test,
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

/-- The one-degree-of-freedom noncentral chi-square law with noncentrality `S`, represented as the
law of `(Z + √S)²` for `Z ~ N(0,1)`. The statistical interpretation uses `S ≥ 0`; for a negative
input `Real.sqrt` is totalized to zero. -/
noncomputable def noncentralChiSquareOne (S : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(gaussianReal (Real.sqrt S) 1).map (fun z : ℝ => z ^ 2), inferInstance⟩

/-- Rejection probability under the one-degree-of-freedom noncentral chi-square law at the central
chi-square upper critical value for level `α`. -/
noncomputable def interactionPower (S α : ℝ) : ℝ :=
  (noncentralChiSquareOne S : Measure ℝ).real (Ioi (chiSquareCriticalValue 1 α))

/-- **Power of local-ancestry and SNP interaction tests** (Aschard et al. 2015, equations (5)--(8)).
Let `M` be the single-causal-variant interaction model above and let `N` be the number of
individuals. Write

* `S_S = N ρ²(Y, G₁ G₂)` for the sequence test;
* `S_L = S_S ρ²(G₁ G₂, L₁ L₂)` for the local-ancestry test;
* `S_G = S_S ρ²(G₁ G₂, G₁tag G₂tag)` for the tag-SNP test.

Their common null reference is central `χ²₁`: setting the noncentrality to zero in
`noncentralChiSquareOne` gives `chiSquareMeasure 1`. At a level `a`, the alternative rejection
probability is

`1 - F(chiSquareCriticalValue 1 a | 1, S)`,

where `F` is the cumulative distribution function of `noncentralChiSquareOne S`. For a family-wise
level `α`, substitute the pairwise Bonferroni levels `α / choose nS 2`, `α / choose nL 2`, and
`α / choose nG 2` for the sequence, local-ancestry and tag-SNP strategies respectively. The
intended statistical regime has `0 < α < 1` and at least two predictors of each kind; the formulas
use Lean's totalized division outside it.

Source: H. Aschard, A. Gusev, R. Brown and B. Pasaniuc, "Leveraging local ancestry to detect
gene-gene interactions in genome-wide data", BMC Genetics 16 (2015), 124, Methods, equations
(3)--(8), <https://doi.org/10.1186/s12863-015-0283-z>. -/
public theorem_wanted localAncestryInteraction_power {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : SingleCausalInteractionModel P)
    (N nS nL nG : ℕ) (α : ℝ) :
    let SS := sequenceNoncentrality P N M.Y M.G₁ M.G₂
    let SL := localAncestryNoncentrality P N M.Y M.G₁ M.G₂ M.L₁ M.L₂
    let SG := tagSNPNoncentrality P N M.Y M.G₁ M.G₂ M.G₁tag M.G₂tag
    let αS := pairwiseBonferroniLevel α nS
    let αL := pairwiseBonferroniLevel α nL
    let αG := pairwiseBonferroniLevel α nG
    (noncentralChiSquareOne 0 : Measure ℝ) = chiSquareMeasure 1 ∧
      interactionPower SS αS =
        1 - cdf (noncentralChiSquareOne SS) (chiSquareCriticalValue 1 αS) ∧
      interactionPower SL αL =
        1 - cdf (noncentralChiSquareOne SL) (chiSquareCriticalValue 1 αL) ∧
      interactionPower SG αG =
        1 - cdf (noncentralChiSquareOne SG) (chiSquareCriticalValue 1 αG)

end WantedExt.Biology.StatisticalGenetics.LocalAncestryInteractionPowerWanted
