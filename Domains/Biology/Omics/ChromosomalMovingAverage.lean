/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Moving-average chromosomal expression profile

Chung, Eum, Lee et al., *Single-cell RNA-seq enables comprehensive tumour and immune cell
profiling in primary breast cancer*, Nature Communications 8, 15081 (2017), Methods,
“Copy number inference from RNA-seq data” (DOI: 10.1038/ncomms15081; PMCID: PMC5424158).
They standardize normalized expression against normal breast tissue, sort by chromosome and
start coordinate, smooth over 150 genes, then center each cell's profile across genes.

We use population variance (divisor equal to the panel size) and discard zero-variance genes
before indexing each chromosome. Coordinates are zero-based ranks in the supplied retained-gene
order, not base-pair distances. Only full windows within a single chromosome contribute. With
`w = 150` there are 74 genes before and 75 after the reported position. The variance divisor and
this precise endpoint convention are modeling choices, not specified in the paper's Methods.
-/

@[expose] public section

namespace Domains.Biology.Omics.ChromosomalMovingAverage

open Finset MathlibExt.Probability.FiniteProbability
variable {ι G : Type*} [Fintype ι]

/-- Subtract the mean over the supplied positions. For a cell these are its valid window
centers across all chromosomes; for a reference gene these are the normal panel samples. -/
noncomputable def recenter (x : ι → ℝ) (i : ι) : ℝ := x i - univ.expect x

/-- The centered profile has zero mean. -/
theorem expect_recenter [Nonempty ι] (x : ι → ℝ) : univ.expect (recenter x) = 0 := by
  change (univ.expect fun i ↦ x i - univ.expect x) = 0
  rw [expect_sub_distrib, Fintype.expect_const, sub_self]

/-- Shifting every position by the same amount leaves the centered profile unchanged. -/
theorem recenter_add_const [Nonempty ι] (x : ι → ℝ) (b : ℝ) :
    recenter (fun i ↦ x i + b) = recenter x := by
  funext i
  simp [recenter, expect_add_distrib]

/-- Variance with respect to the uniform distribution on a finite panel. -/
noncomputable def panelVariance (x : ι → ℝ) : ℝ := univ.expect fun i ↦ (recenter x i) ^ 2

/-- Reference standard deviation for one gene, computed at the same scale as the query cell. -/
noncomputable def referenceSD (x : ι → ℝ) : ℝ := √(panelVariance x)

/-- Only genes with positive reference standard deviation can index a standardized cell. -/
abbrev RetainedGene (ref : G → ι → ℝ) := {g : G // 0 < referenceSD (ref g)}

/-- The z-score of a cell's normalized expression at one retained gene. -/
noncomputable def zScore (ref : G → ι → ℝ) (y : G → ℝ) (g : RetainedGene ref) : ℝ :=
  (y g - univ.expect (ref g)) / referenceSD (ref g)

/-- On a constant reference panel this gene has zero standard deviation and cannot be retained. -/
@[simp] theorem referenceSD_const [Nonempty ι] (b : ℝ) : referenceSD (fun _ : ι ↦ b) = 0 := by
  simp [referenceSD, panelVariance, recenter]

/-- Squaring the reference standard deviation recovers the population variance. -/
theorem referenceSD_sq (x : ι → ℝ) : referenceSD x ^ 2 = panelVariance x :=
  Real.sq_sqrt (expect_nonneg fun i _ ↦ sq_nonneg (recenter x i))

private theorem expect_eq_sampleMean (x : ι → ℝ) : univ.expect x = sampleMean x := by
  rw [Fintype.expect_eq_sum_div_card, sampleMean_eq_sum_div]

/-- The reference-panel variance is exactly the shared sample variance with divisor `n`. -/
theorem panelVariance_eq_sampleVar (x : ι → ℝ) : panelVariance x = sampleVar x := by
  simp only [panelVariance, recenter, expect_eq_sampleMean, sampleMean_eq_sum_div, sampleVar]

/-- On a member of the reference panel, the query-cell z-score agrees with standardization
of that gene's reference observations. -/
theorem zScore_reference_eq_standardize (ref : G → ι → ℝ) (g : RetainedGene ref) :
    (fun i ↦ zScore ref (fun k ↦ ref k i) g) = standardize (ref g) := by
  funext i
  rw [zScore, referenceSD, panelVariance_eq_sampleVar, expect_eq_sampleMean, standardize]

/-- A retained gene's reference z-scores have mean zero. -/
theorem expect_zScore (ref : G → ι → ℝ) (g : RetainedGene ref) :
    (univ.expect fun i ↦ zScore ref (fun k ↦ ref k i) g) = 0 := by
  rw [zScore_reference_eq_standardize, expect_eq_sampleMean, sampleMean_standardize]

/-- A retained gene's reference z-scores have population variance one. -/
theorem panelVariance_zScore (ref : G → ι → ℝ) (g : RetainedGene ref) :
    panelVariance (fun i ↦ zScore ref (fun k ↦ ref k i) g) = 1 := by
  rw [zScore_reference_eq_standardize, panelVariance_eq_sampleVar]
  apply sampleVar_standardize
  rw [← panelVariance_eq_sampleVar, ← referenceSD_sq]
  exact pow_ne_zero _ g.property.ne'

/-- Recomputing both reference moments after a positive affine change of scale multiplies the
standard deviation by the slope, regardless of the offset. -/
theorem referenceSD_affine [Nonempty ι] (x : ι → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    referenceSD (fun i ↦ a * x i + b) = a * referenceSD x := by
  have hc (i : ι) : recenter (fun j ↦ a * x j + b) i = a * recenter x i := by
    simp only [recenter, expect_add_distrib, ← mul_expect, Fintype.expect_const]
    ring
  simp only [referenceSD, panelVariance, hc, mul_pow, ← mul_expect]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

/-- A positive affine change of units for each gene leaves its z-score unchanged when applied
both to the normal reference and to the cell. Retention is preserved as well. -/
theorem zScore_affine [Nonempty ι] (ref : G → ι → ℝ) (y a b : G → ℝ)
    (ha : ∀ k, 0 < a k) (g : RetainedGene ref) :
    zScore (fun k i ↦ a k * ref k i + b k) (fun k ↦ a k * y k + b k)
      ⟨g, by rw [referenceSD_affine _ (ha g)]; exact mul_pos (ha g) g.property⟩ =
      zScore ref y g := by
  simp only [zScore, referenceSD_affine _ (ha g), expect_add_distrib, ← mul_expect,
    Fintype.expect_const, add_sub_add_right_eq_sub, ← mul_sub]
  exact mul_div_mul_left _ _ (ha g).ne'

/-- Number of genes strictly to the left of the reported gene in a full window. -/
def leftRadius (w : ℕ) : ℕ := (w - 1) / 2

/-- The window at width `2k+1` has `k` neighbors on each side of its center. -/
theorem radii_odd (k : ℕ) : leftRadius (2 * k + 1) = k ∧
    (2 * k + 1) - 1 - leftRadius (2 * k + 1) = k := by
  unfold leftRadius
  omega

/-- At width `2k+2`, the window has `k` neighbors to the left and `k+1` to the right. -/
theorem radii_even (k : ℕ) : leftRadius (2 * k + 2) = k ∧
    (2 * k + 2) - 1 - leftRadius (2 * k + 2) = k + 1 := by
  unfold leftRadius
  omega

/-- In a chromosome with `n` retained genes, `t` admits the entire positive-width window.
The left inequality is essential: natural subtraction alone would silently truncate at zero. -/
abbrev FullWindow (n w t : ℕ) : Prop :=
  0 < w ∧ leftRadius w ≤ t ∧ t - leftRadius w + w ≤ n

/-- Rank on this chromosome of the `j`-th gene of the window. -/
def windowIndex {n w t : ℕ} (h : FullWindow n w t) (j : Fin w) : Fin n :=
  ⟨t - leftRadius w + j, by have := h.2.2; omega⟩

/-- The raw chromosomal expression profile of one cell, before across-gene centering.
The input gives its z-scores in genomic order on just this chromosome. -/
noncomputable def movingAverage {n w t : ℕ} (z : Fin n → ℝ) (h : FullWindow n w t) : ℝ :=
  univ.expect fun j ↦ z (windowIndex h j)

/-- The window average as an equally weighted sum of exactly `w` consecutive genes. -/
theorem movingAverage_eq_sum_div {n w t : ℕ} (z : Fin n → ℝ) (h : FullWindow n w t) :
    movingAverage z h = (∑ j : Fin w, z (windowIndex h j)) / w := by
  simp [movingAverage, expect_eq_sum_div_card]

variable {n w t : ℕ}

/-- The raw profile is linear in the standardized expression values. -/
theorem movingAverage_linear (x y : Fin n → ℝ) (a b : ℝ) (h : FullWindow n w t) :
    movingAverage (fun i ↦ a * x i + b * y i) h =
      a * movingAverage x h + b * movingAverage y h := by
  simp only [movingAverage, expect_add_distrib, ← mul_expect]

/-- A uniform shift passes unchanged through the moving average. -/
theorem movingAverage_add_const (z : Fin n → ℝ) (b : ℝ) (h : FullWindow n w t) :
    movingAverage (fun i ↦ z i + b) h = movingAverage z h + b := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  simp [movingAverage, expect_add_distrib]

/-- Any bounds on the genes of this window also bound its raw profile value. In particular
clipping the input to `[-c,c]` bounds every raw window by that same interval. -/
theorem movingAverage_mem_Icc (z : Fin n → ℝ) (h : FullWindow n w t) {lo hi : ℝ}
    (hz : ∀ j, z (windowIndex h j) ∈ Set.Icc lo hi) : movingAverage z h ∈ Set.Icc lo hi := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  exact ⟨le_expect univ_nonempty fun j _ ↦ (hz j).1, expect_le univ_nonempty fun j _ ↦ (hz j).2⟩

/-- The average lies between the least and the greatest value actually present in the window. -/
theorem movingAverage_mem_windowBounds (z : Fin n → ℝ) (h : FullWindow n w t) :
    let f := fun j ↦ z (windowIndex h j)
    let hs : (univ : Finset (Fin w)).Nonempty := ⟨⟨0, h.1⟩, mem_univ _⟩
    movingAverage z h ∈ Set.Icc (univ.inf' hs f) (univ.sup' hs f) :=
  movingAverage_mem_Icc z h fun j ↦
    ⟨inf'_le _ (mem_univ j), le_sup' (fun k ↦ z (windowIndex h k)) (mem_univ j)⟩

/-- Advancing one full window by one rank removes its first gene and adds the next gene.
Thus updating the raw average takes a constant number of arithmetic operations. -/
theorem movingAverage_slide (z : Fin n → ℝ) (h : FullWindow n w t)
    (h' : FullWindow n w (t + 1)) :
    movingAverage z h' - movingAverage z h =
      (z (windowIndex h' ⟨w - 1, by have := h.1; omega⟩) - z (windowIndex h ⟨0, h.1⟩)) / w := by
  obtain _ | k := w
  · exact False.elim (Nat.lt_irrefl 0 h.1)
  simp only [movingAverage_eq_sum_div, ← sub_div]
  congr 1
  rw [Fin.sum_univ_castSucc (fun j ↦ z (windowIndex h' j)),
    Fin.sum_univ_succ (fun j ↦ z (windowIndex h j))]
  have hidx (j : Fin k) : windowIndex h' j.castSucc = windowIndex h j.succ := by
    apply Fin.ext
    change t + 1 - leftRadius (k + 1) + j.val = t - leftRadius (k + 1) + (j.val + 1)
    have := h.2.1
    omega
  simp only [hidx]
  change _ + z (windowIndex h' (Fin.last k)) - (_ + _) =
    z (windowIndex h' (Fin.last k)) - z (windowIndex h 0)
  ring

/-- Even without a stochastic assumption, the magnitude of the raw average is at most the
root mean square of the expression values in the same window. -/
theorem abs_movingAverage_le_rms (z : Fin n → ℝ) (h : FullWindow n w t) :
    |movingAverage z h| ≤ √(movingAverage (fun i ↦ z i ^ 2) h) := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  simpa [movingAverage] using
    univ.expect_mul_sq_le_sq_mul_sq (fun j ↦ z (windowIndex h j)) (fun _ ↦ (1 : ℝ))

/-- A constant-height segment contributes its amplitude times the fraction of the window it
occupies. In particular a short focal segment is diluted, while a whole-window shift survives. -/
theorem movingAverage_segment (z : Fin n → ℝ) (h : FullWindow n w t)
    (segment : Finset (Fin n)) (a : ℝ) :
    movingAverage (fun i ↦ z i + if i ∈ segment then a else 0) h = movingAverage z h +
      ((univ.filter fun j ↦ windowIndex h j ∈ segment).card : ℝ) / w * a := by
  simp only [movingAverage, expect_add_distrib]
  congr 1
  rw [expect_eq_sum_div_card, ← sum_filter]
  simp [div_mul_eq_mul_div]

/-- Centering across reference samples commutes with averaging genes in a fixed window.
This is distinct from the final within-cell centering across valid gene positions. -/
theorem recenter_movingAverage (z : ι → Fin n → ℝ) (h : FullWindow n w t) (i : ι) :
    recenter (fun r ↦ movingAverage (z r) h) i =
      movingAverage (fun g ↦ recenter (fun r ↦ z r g) i) h := by
  simp only [recenter, movingAverage, expect_sub_distrib]
  rw [expect_comm (univ : Finset ι) (univ : Finset (Fin w))]

/-- In a finite panel, a full window of unit-variance, pairwise uncorrelated genes has
variance `1 / w` before within-cell centering. Independence is not needed: only the
population variances and off-diagonal covariances of the genes in this window enter. -/
theorem panelVariance_movingAverage (z : ι → Fin n → ℝ) (h : FullWindow n w t)
    (hunit : ∀ j, panelVariance (fun r ↦ z r (windowIndex h j)) = 1)
    (huncorr : ∀ j k, j ≠ k → (univ.expect fun r ↦
      recenter (fun i ↦ z i (windowIndex h j)) r *
        recenter (fun i ↦ z i (windowIndex h k)) r) = 0) :
    panelVariance (fun r ↦ movingAverage (z r) h) = 1 / w := by
  let : Nonempty (Fin w) := ⟨⟨0, h.1⟩⟩
  let d (j : Fin w) (r : ι) := recenter (fun i ↦ z i (windowIndex h j)) r
  have cov (j k : Fin w) : (univ.expect fun r ↦ d j r * d k r) = if j = k then 1 else 0 := by
    split_ifs with heq
    · subst k
      simpa only [panelVariance, d, ← sq] using hunit j
    · exact huncorr j k heq
  simp only [panelVariance, recenter_movingAverage]
  simp only [movingAverage, sq, Fintype.expect_mul_expect]
  change (univ.expect fun r ↦ univ.expect fun j ↦ univ.expect fun k ↦ d j r * d k r) = _
  rw [expect_comm (univ : Finset ι) (univ : Finset (Fin w))]
  conv_lhs =>
    arg 2; ext j
    rw [expect_comm (univ : Finset ι) (univ : Finset (Fin w))]
  simp only [cov]
  have diag (j : Fin w) : (univ.expect fun k ↦ if j = k then (1 : ℝ) else 0) = 1 / w := by
    simp [expect_eq_sum_div_card]
  simp only [diag, Fintype.expect_const]

variable {C : Type*}

/-- All valid positions for one cell: first choose a chromosome, then a gene rank on it
whose entire window exists. Chromosomes shorter than the window supply no positions. -/
abbrev ProfilePosition (length : C → ℕ) (w : ℕ) :=
  (c : C) × {t : Fin (length c) // FullWindow (length c) w t.val}

/-- The final relative expression profile. Average each chromosome separately, then subtract
one cell-wide mean over all valid gene positions (not one mean per chromosome). -/
noncomputable def centeredProfile [Fintype C] {length : C → ℕ}
    (z : (c : C) → Fin (length c) → ℝ) (p : ProfilePosition length w) : ℝ :=
  recenter (fun q : ProfilePosition length w ↦ movingAverage (z q.1) q.2.property) p

/-- The final expression profile has zero mean across the valid positions of the cell. -/
theorem expect_centeredProfile [Fintype C] {length : C → ℕ} [Nonempty (ProfilePosition length w)]
    (z : (c : C) → Fin (length c) → ℝ) :
    univ.expect (centeredProfile (w := w) z) = 0 := expect_recenter _

/-- A cell-wide uniform shift of standardized expression disappears from its final profile. -/
theorem centeredProfile_add_const [Fintype C] {length : C → ℕ}
    (z : (c : C) → Fin (length c) → ℝ) (b : ℝ) (p : ProfilePosition length w) :
    centeredProfile (fun c i ↦ z c i + b) p = centeredProfile z p := by
  let : Nonempty (ProfilePosition length w) := ⟨p⟩
  simp only [centeredProfile, movingAverage_add_const, recenter_add_const]

/-- Starting from normalized expression in one cell, standardize against the normal panel,
smooth within each chromosome, and center across all valid positions. `order` enumerates
exactly the retained genes, each once, in the supplied chromosome and start-coordinate order. -/
noncomputable def chromosomalExpressionProfile [Fintype C] (ref : G → ι → ℝ) (y : G → ℝ)
    {length : C → ℕ} (order : ((c : C) × Fin (length c)) ≃ RetainedGene ref)
    (p : ProfilePosition length w) : ℝ :=
  centeredProfile (fun c i ↦ zScore ref y (order ⟨c, i⟩)) p

end Domains.Biology.Omics.ChromosomalMovingAverage
