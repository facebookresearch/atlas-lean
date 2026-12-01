/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Matrix

/-!
# Power-law calibration of cell-type enrichment scores

Rows of `A` are cell types and columns are bulk samples. Its entries are already averages of
signature scores, not counts or fractions. For each row xCell subtracts the minimum over the
samples, divides by 5000, raises to a learned positive real power, and only then divides by the
product of two positive calibration factors. Sequencing and microarray data have separate fits.

The power is fitted over 0.8%–25.6% synthetic abundance and averaged across reference sources.
The first divisor is the subsequent regression slope; the second is the *pre-normalization*
diagonal response to a 25% mixture against 75% control. These are inputs, not parameters
estimated here. Approximate linearity is an empirical observation, not an exact fraction law:
the lowest training fraction (0.8%) has shifted score zero.

## Reference

Dvir Aran, Zicheng Hu, Atul J. Butte, “xCell: digitally portraying the tissue cellular
heterogeneity landscape”, *Genome Biology* **18**, 220 (2017), Methods, “Learning parameters
for raw score transformation”, “Learning the spillover compensation reference matrix”, and
“Calculating scores for a mixture”, steps (3)–(4). https://doi.org/10.1186/s13059-017-1349-1
-/

@[expose] public section

namespace Domains.Biology.Omics.PowerLawEnrichmentCalibration

/-- The divisor applied to the minimum-shifted raw scores, before exponentiation. -/
def xCellScale : ℝ := 5000

/-- The xCell divisor is strictly positive. -/
theorem xCellScale_pos : 0 < xCellScale := by norm_num [xCellScale]

variable {C N : ℕ}

/-- Minimum raw score in one cell-type row. An empty cohort has no such minimum. -/
noncomputable def rowMinimum (hN : 0 < N) (a : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) a

/-- Every raw score is at least its row minimum. -/
theorem rowMinimum_le (hN : 0 < N) (a : Fin N → ℝ) (j : Fin N) : rowMinimum hN a ≤ a j :=
  Finset.inf'_le a (Finset.mem_univ j)

/-- Some sample realizes the minimum, without requiring the minimizing sample to be unique. -/
theorem rowMinimum_attained (hN : 0 < N) (a : Fin N → ℝ) : ∃ j, a j = rowMinimum hN a := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) a
  exact ⟨j, hj.symm⟩

/-- Raw scores after subtracting each cell type's own minimum across samples. -/
noncomputable def shiftedScore (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ) :
    Matrix (Fin C) (Fin N) ℝ := Matrix.of fun i j ↦ A i j - rowMinimum hN (A i)

/-- The shifted score matrix is entrywise nonnegative. -/
theorem shiftedScore_nonneg (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ) (i : Fin C) (j : Fin N) :
    0 ≤ shiftedScore hN A i j := sub_nonneg.mpr (rowMinimum_le hN (A i) j)

/-- **Power-law calibration.** For each type `i`, raise the shifted and rescaled score to
`P i` and divide by the product of the fitted slope `V₁ i` and reference diagonal `V₂ i`.
The intended domain has strictly positive power, slope, reference diagonal and scale; the
real-valued expression outside this domain uses Lean's total real division and power. -/
noncomputable def calibratedScore (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ)
    (P V₁ V₂ : Fin C → ℝ) (scale : ℝ := xCellScale) : Matrix (Fin C) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (shiftedScore hN A i j / scale) ^ P i / (V₁ i * V₂ i)

variable {hN : 0 < N} {A : Matrix (Fin C) (Fin N) ℝ} {P V₁ V₂ : Fin C → ℝ}
  {scale : ℝ} {i : Fin C} {j k : Fin N}

/-- Nonnegative inputs to the power and positive divisors give a nonnegative calibrated score. -/
theorem calibratedScore_nonneg (hs : 0 < scale) (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    0 ≤ calibratedScore hN A P V₁ V₂ scale i j :=
  div_nonneg (Real.rpow_nonneg (div_nonneg (shiftedScore_nonneg hN A i j) hs.le) _)
    (mul_pos h₁ h₂).le

/-- Exactly the samples attaining the row minimum score zero, including ties. -/
theorem calibratedScore_eq_zero_iff (hs : 0 < scale) (hp : 0 < P i)
    (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    calibratedScore hN A P V₁ V₂ scale i j = 0 ↔ A i j = rowMinimum hN (A i) := by
  change (shiftedScore hN A i j / scale) ^ P i / (V₁ i * V₂ i) = 0 ↔ _
  rw [div_eq_zero_iff, Real.rpow_eq_zero_iff_of_nonneg
    (div_nonneg (shiftedScore_nonneg hN A i j) hs.le), div_eq_zero_iff]
  simp [hs.ne', hp.ne', h₁.ne', h₂.ne', shiftedScore, sub_eq_zero]

/-- Every nonempty row has a zero calibrated score at an actual minimizing sample. -/
theorem exists_minimum_zero (hs : 0 < scale) (hp : 0 < P i) (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    ∃ j, A i j = rowMinimum hN (A i) ∧ calibratedScore hN A P V₁ V₂ scale i j = 0 := by
  obtain ⟨j, hj⟩ := rowMinimum_attained hN (A i)
  exact ⟨j, hj, (calibratedScore_eq_zero_iff hs hp h₁ h₂).mpr hj⟩

/-- Strict ordering of samples is both preserved and reflected within a cell type. There is
no comparison here between rows with different baselines or fitted constants. -/
theorem calibratedScore_lt_iff (hs : 0 < scale) (hp : 0 < P i) (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    calibratedScore hN A P V₁ V₂ scale i j < calibratedScore hN A P V₁ V₂ scale i k ↔
      A i j < A i k := by
  change (_ ^ P i / (V₁ i * V₂ i) : ℝ) < _ ^ P i / (V₁ i * V₂ i) ↔ _
  rw [div_lt_div_iff_of_pos_right (mul_pos h₁ h₂), Real.rpow_lt_rpow_iff
    (div_nonneg (shiftedScore_nonneg hN A i j) hs.le)
    (div_nonneg (shiftedScore_nonneg hN A i k) hs.le) hp, div_lt_div_iff_of_pos_right hs]
  exact sub_lt_sub_iff_right _

/-- A separate additive offset per cell type cancels from the whole calibrated matrix.
Choosing offsets supported on one row gives single-row translation invariance. -/
theorem calibratedScore_add_row_offsets (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ)
    (P V₁ V₂ : Fin C → ℝ) (scale : ℝ) (c : Fin C → ℝ) :
    calibratedScore hN (Matrix.of fun i j ↦ A i j + c i) P V₁ V₂ scale =
      calibratedScore hN A P V₁ V₂ scale := by
  ext i j
  have hm : rowMinimum hN (fun k ↦ A i k + c i) = rowMinimum hN (A i) + c i :=
    (map_finset_inf' (OrderIso.addRight (c i))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (A i)).symm
  change ((A i j + c i - rowMinimum hN (fun k ↦ A i k + c i)) / scale) ^ P i / _ =
    ((A i j - rowMinimum hN (A i)) / scale) ^ P i / _
  rw [hm, add_sub_add_right_eq_sub]

/-- Exact inversion of an *ideal* synthetic dose response: the raw excess over baseline is
`scale * (f * (V₁ i * V₂ i)) ^ (P i)⁻¹`. This hypothesis concerns raw scores, not the output
of calibration. An empirically fitted power and slope alone do not imply it. -/
theorem calibratedScore_eq_abundance (hs : 0 < scale) (hp : 0 < P i)
    (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) {f : ℝ} (hf : 0 ≤ f)
    (hraw : A i j = rowMinimum hN (A i) + scale * (f * (V₁ i * V₂ i)) ^ (P i)⁻¹) :
    calibratedScore hN A P V₁ V₂ scale i j = f := by
  change ((A i j - rowMinimum hN (A i)) / scale) ^ P i / (V₁ i * V₂ i) = f
  rw [hraw, add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne',
    Real.rpow_inv_rpow (mul_nonneg hf (mul_pos h₁ h₂).le) hp.ne',
    mul_div_cancel_right₀ _ (mul_pos h₁ h₂).ne']

/-- The 25% reference mixture is normalized to one, not to the absolute fraction `1/4`,
when its positive once-calibrated response is used as the second divisor. -/
theorem calibratedScore_eq_one_of_reference (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i)
    (href : (shiftedScore hN A i j / scale) ^ P i / V₁ i = V₂ i) :
    calibratedScore hN A P V₁ V₂ scale i j = 1 := by
  apply (div_eq_iff (mul_pos h₁ h₂).ne').mpr
  rw [one_mul, mul_comm (V₁ i)]
  exact (div_eq_iff h₁.ne').mp href

/-- The directed parent/child mask, supplied with the classification used for compensation.
`none` marks a parent, `some p` a child of `p`. A parent uses other parents; a child uses
siblings and parents other than its own. The diagonal is handled separately. -/
def compensationAllowed (parent : Fin C → Option (Fin C)) (i j : Fin C) : Bool :=
  match parent i, parent j with
  | none, none => true
  | none, some _ => false
  | some p, none => decide (j ≠ p)
  | some p, some q => decide (p = q)

/-- **Spillover correction matrix.** `R i j` is the pre-normalization score of type `i` in the
25% mixture of type `j`. Its diagonal `R.diag` supplies `V₂`. Divide by the *row's* diagonal,
preserve that normalized diagonal, zero disallowed off-diagonal pairs, cap the others at `1/2`,
then multiply only those off-diagonal entries by `α` (default `1/2` in the study).
`allowed` is the directed biological mask, not a symmetry assumption: parents compensate
against parents; children against siblings and other parents, not their own parent. -/
noncomputable def spilloverMatrix (R : Matrix (Fin C) (Fin C) ℝ) (allowed : Fin C → Fin C → Bool)
    (α : ℝ := 1 / 2) : Matrix (Fin C) (Fin C) ℝ := Matrix.of fun i j ↦
  if i = j then R i j / R.diag i
  else if allowed i j then α * min (R i j / R.diag i) (1 / 2) else 0

/-- A positive pre-normalization diagonal gives a unit diagonal, independently of attenuation. -/
theorem spilloverMatrix_diag (R : Matrix (Fin C) (Fin C) ℝ) (allowed : Fin C → Fin C → Bool)
    (α : ℝ) (i : Fin C) (hi : 0 < R.diag i) : spilloverMatrix R allowed α i i = 1 := by
  simpa only [spilloverMatrix, Matrix.of_apply, ↓reduceIte, Matrix.diag] using div_self hi.ne'

/-- Nonnegative reference scores and attenuation give nonnegative spillover coefficients. -/
theorem spilloverMatrix_nonneg (R : Matrix (Fin C) (Fin C) ℝ) (allowed : Fin C → Fin C → Bool)
    {α : ℝ} (hα : 0 ≤ α) (hR : ∀ i j, 0 ≤ R i j) (i j : Fin C) :
    0 ≤ spilloverMatrix R allowed α i j := by
  have hratio := div_nonneg (hR i j) (hR i i)
  simp only [spilloverMatrix, Matrix.of_apply, Matrix.diag]
  split_ifs
  · exact hratio
  · exact mul_nonneg hα (le_min hratio (by norm_num))
  · exact le_rfl

open Matrix

/-- The Euclidean length of `K * x - t`. The explicit `2` matters: the ordinary norm on a
function `Fin C → ℝ` is the maximum norm, not the least-squares objective. -/
noncomputable def compensationResidual (K : Matrix (Fin C) (Fin C) ℝ) (t x : Fin C → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (K *ᵥ x - t)‖

/-- **Nonnegative least-squares spillover compensation.** For one sample take its column
`t i = T i j` across all cell types. A compensated vector `x` is nonnegative and minimizes
`‖K * x - t‖₂` among all nonnegative vectors. No unit-sum or uniqueness constraint is imposed. -/
def IsCompensation (K : Matrix (Fin C) (Fin C) ℝ) (t x : Fin C → ℝ) : Prop :=
  0 ≤ x ∧ IsMinOn (compensationResidual K t) (Set.Ici 0) x

/-- A feasible exact fit is a solution even when the reference matrix is singular. -/
theorem isCompensation_of_exact {K : Matrix (Fin C) (Fin C) ℝ} {t x : Fin C → ℝ}
    (hx : 0 ≤ x) (hfit : K *ᵥ x = t) : IsCompensation K t x := by
  refine ⟨hx, isMinOn_iff.mpr fun y _ ↦ ?_⟩
  simp [compensationResidual, hfit]

private theorem le_mulVec_of_nonneg_unit_diag {K : Matrix (Fin C) (Fin C) ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hd : ∀ i, K i i = 1) {x : Fin C → ℝ} (hx : 0 ≤ x) (i : Fin C) :
    x i ≤ (K *ᵥ x) i := by
  calc
    x i = K i i * x i := by rw [hd, one_mul]
    _ ≤ ∑ j, K i j * x j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hK i j) (hx j)) (Finset.mem_univ i)

/-- The nonnegative least-squares problem has a solution for every target when the compensation
matrix is nonnegative with unit diagonal, even without an inverse. Indeed, any feasible vector
fitting at least as well as zero lies in a compact box, since `x i ≤ (K *ᵥ x) i`. -/
theorem exists_compensation (K : Matrix (Fin C) (Fin C) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hd : ∀ i, K i i = 1) (t : Fin C → ℝ) : ∃ x, IsCompensation K t x := by
  let u : Fin C → ℝ := fun i ↦ |t i| + compensationResidual K t 0
  have hzero : (0 : Fin C → ℝ) ∈ Set.Icc 0 u :=
    ⟨le_rfl, fun i ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)⟩
  have hc : Continuous (compensationResidual K t) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin C ↦ ℝ)).comp
      ((continuous_const.matrix_mulVec continuous_id).sub continuous_const)).norm
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hzero⟩ hc.continuousOn
  refine ⟨x, hx.1, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  by_cases hr : compensationResidual K t y ≤ compensationResidual K t 0
  · apply isMinOn_iff.mp hmin y
    refine ⟨hy, fun i ↦ ?_⟩
    have hcoord : (K *ᵥ y) i - t i ≤ compensationResidual K t y :=
      (Real.le_norm_self _).trans (PiLp.norm_apply_le (WithLp.toLp 2 (K *ᵥ y - t)) i)
    have hdiag := le_mulVec_of_nonneg_unit_diag hK hd hy i
    change y i ≤ |t i| + compensationResidual K t 0
    linarith [le_abs_self (t i)]
  · exact (isMinOn_iff.mp hmin 0 hzero).trans (le_of_not_ge hr)

/-- Compensate every sample column of the transformed score matrix. The result has the same
cell-type-by-sample shape, including when there are no columns to compensate. -/
theorem exists_compensatedScores (K : Matrix (Fin C) (Fin C) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hd : ∀ i, K i i = 1) (T : Matrix (Fin C) (Fin N) ℝ) :
    ∃ X : Matrix (Fin C) (Fin N) ℝ, ∀ j, IsCompensation K (fun i ↦ T i j) (fun i ↦ X i j) := by
  choose x hx using fun j : Fin N ↦ exists_compensation K hK hd (fun i ↦ T i j)
  exact ⟨Matrix.of fun i j ↦ x j i, hx⟩

end Domains.Biology.Omics.PowerLawEnrichmentCalibration
