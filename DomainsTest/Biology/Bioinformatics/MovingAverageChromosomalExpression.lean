/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.MovingAverageChromosomalExpression

/-!
# Checks for single-cell chromosomal expression and exome agreement

Four retained genes lie 5 Mb apart. Two cells have opposite rank trends; the second has
three times the slope of the first in magnitude. The matching DNA data contain an unpaired bin
and unequal numbers of measurements per bin. Equal-coordinate and chromosome-end cases test
that physical bins and gene-count windows are not interchangeable.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.MovingAverageChromosomalExpression

open Domains.Biology.Omics.ChromosomalMovingAverage
open Domains.Biology.Bioinformatics.MovingAverageChromosomalExpression
open MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.RefittedCorrelation
open Finset

private abbrev Pos := ProfilePosition (fun _ : Unit ↦ 4) 1

private def pos (j : Fin 4) : Pos :=
  ⟨(), j, by have := j.isLt; change 0 < 1 ∧ 0 ≤ j.val ∧ j.val - 0 + 1 ≤ 4; omega⟩

private def panel (_ : Fin 4) : Fin 2 → ℝ := ![-1, 1]

private theorem refMean (g : Fin 4) : sampleMean (panel g) = 0 := by
  norm_num [sampleMean_eq_sum_div, Fin.sum_univ_two, panel]

private theorem refVar (g : Fin 4) : sampleVar (panel g) = 1 := by
  norm_num [sampleVar, sampleMean_eq_sum_div, Fin.sum_univ_two, panel]

private def genome : GenomicOrder panel (fun _ : Unit ↦ 4) where
  chrom _ := ()
  start g := 5000000 * g.val
  order :=
    { toFun := fun p ↦ ⟨p.2, by rw [refVar]; norm_num⟩
      invFun := fun g ↦ ⟨(), g.val⟩
      left_inv := by rintro ⟨⟨⟩, j⟩; rfl
      right_inv := fun _ ↦ rfl }
  chrom_order _ _ := rfl
  start_mono _ _ _ hij := Nat.mul_le_mul_left 5000000 hij

private def expr (i : Fin 2) (g : Fin 4) : ℝ :=
  if i = 0 then -(g.val : ℝ) else 3 * (g.val : ℝ)

private theorem singletonWindow (i : Fin 2) (p : Pos) :
    movingAverage (fun j ↦ zScore panel (expr i) (genome.order ⟨p.1, j⟩)) p.2.property =
      expr i p.2.val := by
  have hj : windowIndex p.2.property (0 : Fin 1) = p.2.val := by
    apply Fin.ext
    simp [windowIndex, leftRadius]
  rw [movingAverage_eq_sum_div, Fin.sum_univ_one, hj]
  simp [zScore, genome, refMean, refVar]

private theorem allPos : (univ : Finset Pos) = {pos 0, pos 1, pos 2, pos 3} := by decide

private theorem cellMean (p : Pos) :
    (univ.expect fun i : Fin 2 ↦ chromosomalExpressionProfile panel (expr i) genome p) =
      (p.2.val.val : ℝ) - 3 / 2 := by
  have hn₀ : pos 0 ∉ ({pos 1, pos 2, pos 3} : Finset Pos) := by decide
  have hn₁ : pos 1 ∉ ({pos 2, pos 3} : Finset Pos) := by decide
  have hn₂ : pos 2 ≠ pos 3 := by decide
  simp only [chromosomalExpressionProfile, centeredProfile, recenter, singletonWindow,
    expect_eq_sum_div_card, allPos, Fin.sum_univ_two, card_insert_of_notMem hn₀,
    card_insert_of_notMem hn₁, card_pair hn₂, sum_insert hn₀, sum_insert hn₁,
    sum_pair hn₂, card_univ, Fintype.card_fin]
  norm_num [expr, pos]
  ring

-- Width 150 fits at just one of the two middle genes of a 150-gene chromosome.
example : FullWindow 150 150 74 ∧ ¬FullWindow 150 150 75 ∧ ¬FullWindow 149 150 74 := by decide

-- Two overlapping windows of width three differ by three in the rising cell.
example : let p : ProfilePosition (fun _ : Unit ↦ 4) 3 := ⟨(), 2, by decide⟩
    let q : ProfilePosition (fun _ : Unit ↦ 4) 3 := ⟨(), 1, by decide⟩
    chromosomalExpressionProfile panel (expr 1) genome p -
      chromosomalExpressionProfile panel (expr 1) genome q = 3 := by
  dsimp only
  rw [profile_sub_profile]
  norm_num [Fin.sum_univ_succ, zScore, refMean, refVar, genome, windowIndex, leftRadius, expr]

-- Adding two reference standard deviations to the decreasing cell does not change its profile.
example : chromosomalExpressionProfile panel (fun g ↦ expr 0 g + 2) genome (pos 0) =
    chromosomalExpressionProfile panel (expr 0) genome (pos 0) := by
  simpa [refVar] using profile_add_referenceSD panel (expr 0) genome 2 (pos 0)

private noncomputable def pooled (p : Pos) : ℝ := (p.2.val.val : ℝ) - 3 / 2

private theorem pooled_pos (j : Fin 4) : pooled (pos j) = (j.val : ℝ) - 3 / 2 := rfl

example : IsCandidateRun pooled () (pos 0).2 (pos 1).2 false ∧
    IsCandidateRun pooled () (pos 2).2 (pos 3).2 true := by
  constructor
  · refine ⟨by decide, fun t _ ht ↦ ?_⟩
    change t.val.val ≤ 1 at ht
    change (t.val.val : ℝ) - 3 / 2 < 0
    have : (t.val.val : ℝ) ≤ 1 := by exact_mod_cast ht
    linarith
  · refine ⟨by decide, fun t ht _ ↦ ?_⟩
    change 2 ≤ t.val.val at ht
    change 0 < (t.val.val : ℝ) - 3 / 2
    have : (2 : ℝ) ≤ t.val.val := by exact_mod_cast ht
    linarith

-- Opposite signs cannot make one gain run; a zero score is not a loss either.
example : ¬IsCandidateRun pooled () (pos 1).2 (pos 2).2 true ∧
    ¬IsCandidateRun (fun _ : Pos ↦ 0) () (pos 0).2 (pos 0).2 false := by
  constructor
  · intro h
    have ht := h.2 (pos 1).2 le_rfl (by decide)
    change 0 < pooled (pos 1) at ht
    norm_num [pooled_pos] at ht
  · intro h
    exact lt_irrefl (0 : ℝ) (h.2 _ le_rfl le_rfl)

private abbrev bp : ℕ+ := 10000000

private def start (p : Pos) : ℕ := 5000000 * p.2.val.val

private def locus (e : Fin 4) : Unit × ℕ := ((), ![0, 10000000, 19999999, 20000000] e)

private def dna : Fin 4 → ℝ := ![4, 2, 0, 100]

private abbrev Bin := ↥(sharedCopyNumberBins bp start locus)

private def b₀ : Bin := ⟨((), 0), by decide⟩
private def b₁ : Bin := ⟨((), 1), by decide⟩

-- The DNA-only bin starting at 20 Mb is omitted, not treated as a zero RNA observation.
example : sharedCopyNumberBins bp start locus = {((), 0), ((), 1)} := by decide

-- Equal base-pair coordinates on different chromosomes are not matched.
example : sharedCopyNumberBins 10 (fun _ : ProfilePosition (fun _ : Bool ↦ 1) 1 ↦ 0)
    (fun _ : Unit ↦ (true, 0)) = {(true, 0)} := by decide

private theorem bin₀Means (x : Pos → ℝ) (d : Fin 4 → ℝ) :
    copyNumberBinMeans bp start locus x d b₀ = ((x (pos 0) + x (pos 1)) / 2, d 0) := by
  have hr : (univ.filter fun p : Pos ↦ (p.1, start p / bp.val) = b₀.val) =
      {pos 0, pos 1} := by decide
  have hd : (univ.filter fun e : Fin 4 ↦ ((locus e).1, (locus e).2 / bp.val) = b₀.val) =
      {0} := by decide
  have h : pos 0 ≠ pos 1 := by decide
  unfold copyNumberBinMeans
  rw [hr, hd]
  simp [expect_eq_sum_div_card, h]

private theorem bin₁Means (x : Pos → ℝ) (d : Fin 4 → ℝ) :
    copyNumberBinMeans bp start locus x d b₁ =
      ((x (pos 2) + x (pos 3)) / 2, (d 1 + d 2) / 2) := by
  have hr : (univ.filter fun p : Pos ↦ (p.1, start p / bp.val) = b₁.val) =
      {pos 2, pos 3} := by decide
  have hd : (univ.filter fun e : Fin 4 ↦ ((locus e).1, (locus e).2 / bp.val) = b₁.val) =
      {1, 2} := by decide
  have h : pos 2 ≠ pos 3 := by decide
  have h' : (1 : Fin 4) ≠ 2 := by decide
  unfold copyNumberBinMeans
  rw [hr, hd]
  simp [expect_eq_sum_div_card, h, h']

-- At 10 Mb the bin changes. Each assay supplies its own divisor, and each shared bin one pair.
private theorem means₀ : copyNumberBinMeans bp start locus pooled dna b₀ = (-1, 4) := by
  rw [bin₀Means]
  norm_num [pooled_pos, dna]

private theorem means₁ : copyNumberBinMeans bp start locus pooled dna b₁ = (1, 1) := by
  rw [bin₁Means]
  norm_num [pooled_pos, dna]

-- End-to-end: the two RNA bin means increase while the two exome bin means decrease.
example : exomeAgreement? panel genome expr 1 bp locus dna = some (-1) := by
  let means := copyNumberBinMeans bp start locus pooled dna
  have h₀ : means b₀ = (-1, 4) := means₀
  have h₁ : means b₁ = (1, 1) := means₁
  have hB : (univ : Finset Bin) = {b₀, b₁} := by decide
  have hne : b₀ ≠ b₁ := by decide
  have hs (p : Pos) : (univ.expect fun i : Fin 2 ↦
      chromosomalExpressionProfile panel (expr i) genome p) = pooled p := cellMean p
  unfold exomeAgreement?
  simp only [hs]
  change signedPearson? (fun b ↦ (means b).1) (fun b ↦ (means b).2) = some (-1)
  have hc : Fintype.card Bin = 2 := by rw [← card_univ, hB, card_pair hne]
  have hsqrt : √(9 : ℝ) = 3 := by norm_num [Real.sqrt_eq_iff_mul_self_eq]
  norm_num [signedPearson?, sxy, sampleMean_eq_sum_div, hB, hne, hc, h₀, h₁, hsqrt]

-- A single shared bin has zero variance; lack of a correlation is not a correlation of zero.
example : exomeAgreement? panel genome expr 1 100000000 locus dna = none := by
  let B := ↥(sharedCopyNumberBins 100000000 start locus)
  have h : Subsingleton B := ⟨by decide⟩
  have noCorr (x y : B → ℝ) : signedPearson? x y = none := by
    have hn : ¬0 < Real.sqrt (sxy x x * sxy y y) := by
      rintro hp
      obtain ⟨⟨i, j, hij⟩, _⟩ := (pearsonDenominator_pos_iff x y).mp hp
      exact hij (congrArg x (h.elim i j))
    simp [signedPearson?, hn]
  exact noCorr _ _

end DomainsTest.Biology.Bioinformatics.MovingAverageChromosomalExpression
