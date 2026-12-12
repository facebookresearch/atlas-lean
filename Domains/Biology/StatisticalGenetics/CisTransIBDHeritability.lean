/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.Extr
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Cis and trans heritability from local and genome-wide IBD

The variance-components analysis of Price et al. (2011) estimates the heritability of each
gene's expression from local IBD at the gene (cis) and genome-wide IBD (trans).
`IBDHeritabilityAnalysis` collects its data, and `cisTransIBDAnalysis` builds it from local IBD
blocks and expression data, with the properties its docstring lists.

## Main definitions

* `WantedExt.Biology.CisTransIBDHeritabilityWanted.IBDHeritabilityAnalysis`: the data of the
  analysis.
* `WantedExt.Biology.CisTransIBDHeritabilityWanted.cisTransIBDAnalysis`: the analysis built
  from local IBD blocks and expression data.

## Implementation notes

* Both keep the full names they had as wanted declarations, so that their pages stay linked.
* The genome-wide IBD averages the blocks, so its entries lie in `[0, 1]` and its diagonal is
  `1`. The cis–trans covariance at `(c, t)` is `1 + c (Γ_g - 1) + t (Θ - 1)`, so it is
  injective in `(c, t)` exactly when `Γ_g - 1` and `Θ - 1` are linearly independent, and the
  fit sets in the coordinates `(c, t)` and `(c + t, c)` correspond under that change of
  coordinates.
-/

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

-- The structure's docstring and `cisTransIBDAnalysis`'s describe the fields.
attribute [nolint docBlame] IBDHeritabilityAnalysis.genomeIBD IBDHeritabilityAnalysis.geneIBD
  IBDHeritabilityAnalysis.singleCov IBDHeritabilityAnalysis.cisTransCov
  IBDHeritabilityAnalysis.singleLaw IBDHeritabilityAnalysis.cisTransLaw
  IBDHeritabilityAnalysis.singleFits IBDHeritabilityAnalysis.cisTransFits
  IBDHeritabilityAnalysis.totalCisFits IBDHeritabilityAnalysis.meanComponents
  IBDHeritabilityAnalysis.cisProportion

private theorem mem_Icc_of_mem_ibd {x : ℝ} (hx : x ∈ ({0, 1 / 2, 1} : Set ℝ)) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with rfl | rfl | rfl <;> norm_num

private theorem average_mem_Icc {B : ℕ} (hB : 0 < B) {x : Fin B → ℝ}
    (hx : ∀ b, x b ∈ Set.Icc (0 : ℝ) 1) : (∑ b, x b) / B ∈ Set.Icc (0 : ℝ) 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨div_nonneg (Finset.sum_nonneg fun b _ => (hx b).1) hB'.le, ?_⟩
  rw [div_le_one hB']
  calc ∑ b, x b ≤ ∑ _b : Fin B, (1 : ℝ) := Finset.sum_le_sum fun b _ => (hx b).2
    _ = B := by simp

private theorem isMaxOn_reparam {α β γ : Type*} [Preorder γ] (F : α → γ) (S : Set α)
    (φ : β → α) (ψ : α → β) (hφψ : ∀ a, φ (ψ a) = a) (b : β) :
    IsMaxOn (F ∘ φ) (φ ⁻¹' S) b ↔ IsMaxOn F S (φ b) := by
  simp only [isMaxOn_iff, Function.comp_apply, Set.mem_preimage]
  refine ⟨fun h a ha => ?_, fun h c hc => h _ hc⟩
  simpa [hφψ] using h (ψ a) (by rwa [hφψ])

-- `N > 0`, `G > 0` and the standardized expression data are the source's setting; the
-- construction does not use them.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
public noncomputable def cisTransIBDAnalysis (N G B : ℕ) (hN : 0 < N) (hG : 0 < G) (hB : 0 < B)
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
        LinearIndependent ℝ ![A.geneIBD g - 1, A.genomeIBD - 1])} :=
  let Θ : Matrix (Fin N) (Fin N) ℝ := fun s t => (∑ b, blocks b s t) / B
  let Γ : Fin G → Matrix (Fin N) (Fin N) ℝ := fun g => blocks (geneBlock g)
  let cov : Fin G → ℝ × ℝ → Matrix (Fin N) (Fin N) ℝ := fun g p =>
    p.1 • Γ g + p.2 • Θ + (1 - p.1 - p.2) • 1
  let y : Fin G → EuclideanSpace ℝ (Fin N) := fun g => WithLp.toLp 2 (fun s => expression s g)
  let mean : (Fin G → ℝ × ℝ) → ℝ × ℝ := fun p =>
    ((∑ g, (p g).1) / G, (∑ g, (p g).2) / G)
  ⟨{ genomeIBD := Θ
     geneIBD := Γ
     singleCov := fun h => gremlCov Θ (h, 1 - h)
     cisTransCov := cov
     singleLaw := fun h => multivariateGaussian 0 (gremlCov Θ (h.val, 1 - h.val))
     cisTransLaw := fun g p => multivariateGaussian 0 (cov g p.val)
     singleFits := fun g => {h | (gremlCov Θ (h, 1 - h)).PosDef ∧
       IsMaxOn (fun k => multivariateGaussianPDFReal 0 (gremlCov Θ (k, 1 - k)) (y g))
         {k | (gremlCov Θ (k, 1 - k)).PosDef} h}
     cisTransFits := fun g => {p | (cov g p).PosDef ∧
       IsMaxOn (fun q => multivariateGaussianPDFReal 0 (cov g q) (y g)) {q | (cov g q).PosDef} p}
     totalCisFits := fun g => {p | (cov g (p.2, p.1 - p.2)).PosDef ∧
       IsMaxOn (fun q => multivariateGaussianPDFReal 0 (cov g (q.2, q.1 - q.2)) (y g))
         {q | (cov g (q.2, q.1 - q.2)).PosDef} p}
     meanComponents := mean
     cisProportion := fun p => if (mean p).1 + (mean p).2 = 0 then none
       else some ((mean p).1 / ((mean p).1 + (mean p).2)) },
    by
      have hcov : ∀ g p q, cov g p - cov g q = (p.1 - q.1) • (Γ g - 1) + (p.2 - q.2) • (Θ - 1) :=
        fun g p q => by simp only [cov]; module
      refine ⟨fun _ _ => rfl, fun s t => average_mem_Icc hB fun b => mem_Icc_of_mem_ibd
        (hlocal b s t), fun s => ?_, fun _ => rfl, fun g s t => hlocal _ s t, fun g s => hdiag _ s,
        fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun g p => ?_, fun g p => ?_, fun _ => rfl,
        fun _ => rfl, fun g => ?_⟩
      · have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
        simp [Θ, hdiag, hB']
      · simp only [cov, gremlCov]
        module
      · have key := isMaxOn_reparam (fun q => multivariateGaussianPDFReal 0 (cov g q) (y g))
          {q | (cov g q).PosDef} (fun q => (q.2, q.1 - q.2)) (fun p => (p.1 + p.2, p.1))
          (fun p => by simp) (p.1 + p.2, p.1)
        have hp : ((p.1 + p.2, p.1).2, (p.1 + p.2, p.1).1 - (p.1 + p.2, p.1).2) = p := by
          ext <;> simp
        rw [hp] at key
        change _ ∧ _ ↔
          (cov g ((p.1 + p.2, p.1).2, (p.1 + p.2, p.1).1 - (p.1 + p.2, p.1).2)).PosDef ∧ _
        rw [hp]
        exact and_congr Iff.rfl key.symm
      · rw [LinearIndependent.pair_iff]
        constructor
        · intro hinj s t hst
          have h := hinj (a₁ := (s, t)) (a₂ := (0, 0)) (sub_eq_zero.mp (by
            rw [hcov]; simpa using hst))
          simpa using h
        · intro hli p q hpq
          have h := hli (p.1 - q.1) (p.2 - q.2) (by rw [← hcov]; exact sub_eq_zero.mpr hpq)
          exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)⟩

end WantedExt.Biology.CisTransIBDHeritabilityWanted
