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

/-- Data of the local/genome-wide IBD variance-components analysis; `cisTransIBDAnalysis`
constrains its laws to be centered Gaussian and its parameters to be heritabilities. -/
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
For `N > 0` individuals, `G > 0` genes and `B > 0` genome blocks, take local IBD matrices
`blocks b` with entries in `{0, 1/2, 1}` and diagonal `1`, a block `geneBlock g` for each
gene, and expression data whose gene columns each have mean zero and sum of squares `N`
(a condition on the observed data, not an almost-sure constraint on Gaussian
realizations). The analysis has genome-wide IBD `Θ = (∑ b, blocks b) / B` and local
IBD `Γ_g = blocks (geneBlock g)`; single-component covariance
`gremlCov Θ (h, 1 - h) = h • Θ + (1 - h) • 1`; cis–trans covariance
`c • Γ_g + t • Θ + (1 - c - t) • 1`; centered Gaussian laws at the parameters whose
covariance is positive semidefinite; fit sets of the maximizers of the centered Gaussian
density of gene `g`'s expression vector over the parameters whose covariance is positive
definite, in the coordinates `(c, t)` and `(c + t, c)` (total and cis heritability);
gene averages `((∑ g, c_g) / G, (∑ g, t_g) / G)`; and the cis proportion
`c̄ / (c̄ + t̄)`, undefined when `c̄ + t̄ = 0`. No bounds on fitted variance components
and no existence of a maximizer are asserted. The cis–trans covariance map of gene `g`
is injective exactly when `Γ_g - 1` and `Θ - 1` are linearly independent. Using
genome-wide IBD for trans variation is the source's variance-components model.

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
