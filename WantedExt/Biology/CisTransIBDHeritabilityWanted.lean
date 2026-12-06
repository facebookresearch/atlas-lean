/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.CisTransIBDHeritabilityWanted

open Matrix MeasureTheory ProbabilityTheory MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.GREMLREML

/-- Data of the local/genome-wide IBD variance-components analysis. Parameters are
heritabilities (variance fractions), so a coordinate represents `h²`, not `h`.
Gaussian laws are indexed only by parameters with positive semidefinite covariance;
fit sets and summaries do not select an arbitrary maximizer. -/
structure IBDHeritabilityAnalysis (N G : ℕ) where
  genomeIBD : Matrix (Fin N) (Fin N) ℝ
  geneIBD : Fin G → Matrix (Fin N) (Fin N) ℝ
  singleCov : ℝ → Matrix (Fin N) (Fin N) ℝ
  cisTransCov : Fin G → ℝ × ℝ → Matrix (Fin N) (Fin N) ℝ
  singleLaw : {h : ℝ // (singleCov h).PosSemidef} → Measure (EuclideanSpace ℝ (Fin N))
  cisTransLaw : (g : Fin G) → {p : ℝ × ℝ // (cisTransCov g p).PosSemidef} →
    Measure (EuclideanSpace ℝ (Fin N))
  singleFits : Fin G → Set ℝ
  cisTransFits : Fin G → Set (ℝ × ℝ)
  totalCisFits : Fin G → Set (ℝ × ℝ)
  meanComponents : (Fin G → ℝ × ℝ) → ℝ × ℝ
  cisProportion : (Fin G → ℝ × ℝ) → Option ℝ

/-- **Cis and trans heritability from local and genome-wide IBD** (Price et al. 2011).
For `N` individuals, `G` genes and `B` genome blocks, specify the IBD relationship
matrices, centered Gaussian model families, ordinary maximum-likelihood fit sets,
and summaries of gene-wise fitted variance components. Observed gene expression is
standardized with mean zero and `N`-normalized variance one; this is a condition on
the observed data, not an almost-sure constraint on Gaussian realizations.

The single-component covariance reuses `gremlCov`. In the two-component model, the
coordinates are cis and trans heritability; in the equivalent fit they are total
and cis heritability. Likelihoods use the full expression vector and the centered
Gaussian density. The statistical domain consists of positive definite covariances;
no bounds on fitted variance components or existence of a maximizer are asserted.
Semidefinite covariances remain available as Gaussian laws. Gene averages use a
nonempty gene set, and the cis proportion is undefined when their total is zero.

Separation is covariance identifiability: the two directions `Γ_g - I` and `Θ - I`
are linearly independent exactly when different component pairs give different
covariances. Local IBD variation among relatives supplies the distinction; the
sibling probabilities `1/4, 1/2, 1/4` for `0, 1, 2` shared haplotypes illustrate it.
Using genome-wide IBD for trans variation is the source's variance-components model.

Source: A. L. Price, A. Helgason, G. Thorleifsson, S. A. McCarroll, A. Kong and
K. Stefansson, "Single-tissue and cross-tissue heritability of gene expression via
identity-by-descent in related or unrelated individuals", PLoS Genetics 7 (2011),
e1001317, Methods "Local IBD estimates", "Heritability estimates using genome-wide
IBD only", and "Heritability estimates using both cis and trans IBD".
https://doi.org/10.1371/journal.pgen.1001317 -/
public def_wanted cisTransIBDAnalysis (N G B : ℕ) (hN : 0 < N) (hG : 0 < G) (hB : 0 < B)
    (blocks : Fin B → Matrix (Fin N) (Fin N) ℝ) (geneBlock : Fin G → Fin B)
    (hlocal : ∀ b s t, blocks b s t ∈ ({0, 1 / 2, 1} : Set ℝ))
    (hdiag : ∀ b s, blocks b s s = 1)
    (expression : Matrix (Fin N) (Fin G) ℝ)
    (hstandardized : MathlibExt.Biology.StatisticalGenetics.LDScore.IsStandardized expression) :
    {A : IBDHeritabilityAnalysis N G //
      (∀ s t, A.genomeIBD s t = (∑ b, blocks b s t) / B) ∧
      (∀ s t, A.genomeIBD s t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ s, A.genomeIBD s s = 1) ∧
      (∀ g, A.geneIBD g = blocks (geneBlock g)) ∧
      (∀ g s t, A.geneIBD g s t ∈ ({0, 1 / 2, 1} : Set ℝ)) ∧
      (∀ g s, A.geneIBD g s s = 1) ∧
      (∀ h, A.singleCov h = gremlCov A.genomeIBD (h, 1 - h)) ∧
      (∀ h, A.singleLaw h = multivariateGaussian 0 (A.singleCov h.val)) ∧
      (∀ g p, A.cisTransCov g p =
        p.1 • A.geneIBD g + p.2 • A.genomeIBD + (1 - p.1 - p.2) • 1) ∧
      (∀ g p, A.cisTransLaw g p = multivariateGaussian 0 (A.cisTransCov g p.val)) ∧
      (∀ g h, h ∈ A.singleFits g ↔
        (A.singleCov h).PosDef ∧
        IsMaxOn (fun k => multivariateGaussianPDFReal 0 (A.singleCov k)
          (WithLp.toLp 2 (fun s => expression s g))) {k | (A.singleCov k).PosDef} h) ∧
      (∀ g p, p ∈ A.cisTransFits g ↔
        (A.cisTransCov g p).PosDef ∧
        IsMaxOn (fun q => multivariateGaussianPDFReal 0 (A.cisTransCov g q)
          (WithLp.toLp 2 (fun s => expression s g))) {q | (A.cisTransCov g q).PosDef} p) ∧
      (∀ g p, p ∈ A.totalCisFits g ↔
        (A.cisTransCov g (p.2, p.1 - p.2)).PosDef ∧
        IsMaxOn (fun q => multivariateGaussianPDFReal 0 (A.cisTransCov g (q.2, q.1 - q.2))
          (WithLp.toLp 2 (fun s => expression s g)))
          {q | (A.cisTransCov g (q.2, q.1 - q.2)).PosDef} p) ∧
      (∀ g p, A.cisTransCov g p =
        p.1 • (A.geneIBD g - A.genomeIBD) + gremlCov A.genomeIBD (p.1 + p.2, 1 - (p.1 + p.2))) ∧
      (∀ g p, p ∈ A.cisTransFits g ↔ (p.1 + p.2, p.1) ∈ A.totalCisFits g) ∧
      (∀ p, A.meanComponents p = ((∑ g, (p g).1) / G, (∑ g, (p g).2) / G)) ∧
      (∀ p, A.cisProportion p =
        if (A.meanComponents p).1 + (A.meanComponents p).2 = 0 then none
        else some ((A.meanComponents p).1 / ((A.meanComponents p).1 + (A.meanComponents p).2))) ∧
      (∀ g, Function.Injective (A.cisTransCov g) ↔
        LinearIndependent ℝ ![A.geneIBD g - 1, A.genomeIBD - 1])}

end WantedExt.Biology.CisTransIBDHeritabilityWanted
