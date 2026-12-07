/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Optimization.NonnegativeLeastSquares

/-!
# Power-law calibration of cell-type enrichment scores

Rows of `A` are cell types and columns are bulk samples. Its entries are averages of signature
scores, not counts or fractions. For each row xCell subtracts the minimum over the samples,
rescales by 5000, raises to a learned power, and divides by two calibration factors. Sequencing
and microarray data have separate fits.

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

open MathlibExt.Analysis.Optimization.NonnegativeLeastSquares

/-- `xCellScale = 5000` is the divisor applied after the row-minimum shift and before the power. -/
def xCellScale : ℝ := 5000

/-- The study's fixed divisor satisfies `0 < xCellScale`, since it is `5000`. -/
theorem xCellScale_pos : 0 < xCellScale := by norm_num [xCellScale]

variable {C N : ℕ}

/-- For `hN : 0 < N` and real sample scores `a`, `rowMinimum hN a = min {a j | j ∈ Fin N}`. -/
noncomputable def rowMinimum (hN : 0 < N) (a : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) a

/-- When `0 < N`, the minimum of `a : Fin N → ℝ` is at most `a j` for every sample `j`. -/
theorem rowMinimum_le (hN : 0 < N) (a : Fin N → ℝ) (j : Fin N) : rowMinimum hN a ≤ a j :=
  Finset.inf'_le a (Finset.mem_univ j)

/-- When `0 < N`, every row `a : Fin N → ℝ` has a sample `j` with `a j = rowMinimum hN a`. -/
theorem rowMinimum_attained (hN : 0 < N) (a : Fin N → ℝ) : ∃ j, a j = rowMinimum hN a := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) a
  exact ⟨j, hj.symm⟩

/-- For a cell-type-by-sample matrix `A` with `0 < N` samples, the shifted entry `(i, j)` is
`A i j − minₖ A i k`, using only samples from row `i`. -/
noncomputable def shiftedScore (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ) :
    Matrix (Fin C) (Fin N) ℝ := Matrix.of fun i j ↦ A i j - rowMinimum hN (A i)

/-- For any real score matrix with `0 < N` samples, `0 ≤ shiftedScore hN A i j` at every entry. -/
theorem shiftedScore_nonneg (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ) (i : Fin C) (j : Fin N) :
    0 ≤ shiftedScore hN A i j := sub_nonneg.mpr (rowMinimum_le hN (A i) j)

/-- For `0 < N`, the calibrated score of type `i` in sample `j` is
`((A i j − minₖ A i k) / scale) ^ (P i) / (V₁ i * V₂ i)`, with default `scale = 5000`.
The study uses positive scale, power, slope and reference diagonal. The definition uses Lean's
total real division and power for other inputs as well. -/
noncomputable def calibratedScore (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ)
    (P V₁ V₂ : Fin C → ℝ) (i : Fin C) (j : Fin N) (scale : ℝ := xCellScale) : ℝ :=
  (shiftedScore hN A i j / scale) ^ P i / (V₁ i * V₂ i)

variable {hN : 0 < N} {A : Matrix (Fin C) (Fin N) ℝ} {P V₁ V₂ : Fin C → ℝ}
  {scale : ℝ} {i : Fin C} {j k : Fin N}

/-- In a cohort with `0 < N`, if `0 < scale`, `0 < V₁ i` and `0 < V₂ i`, every calibrated
score in row `i` is nonnegative, for any real power `P i`. -/
theorem calibratedScore_nonneg (hs : 0 < scale) (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    0 ≤ calibratedScore hN A P V₁ V₂ i j scale :=
  div_nonneg (Real.rpow_nonneg (div_nonneg (shiftedScore_nonneg hN A i j) hs.le) _)
    (mul_pos h₁ h₂).le

/-- For `0 < N`, `0 < scale`, `0 < P i`, `0 < V₁ i` and `0 < V₂ i`, sample `j` has
calibrated score zero in row `i` if and only if `A i j` attains that row's minimum. -/
theorem calibratedScore_eq_zero_iff (hs : 0 < scale) (hp : 0 < P i)
    (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    calibratedScore hN A P V₁ V₂ i j scale = 0 ↔ A i j = rowMinimum hN (A i) := by
  change (shiftedScore hN A i j / scale) ^ P i / (V₁ i * V₂ i) = 0 ↔ _
  rw [div_eq_zero_iff, Real.rpow_eq_zero_iff_of_nonneg
    (div_nonneg (shiftedScore_nonneg hN A i j) hs.le), div_eq_zero_iff]
  simp [hs.ne', hp.ne', h₁.ne', h₂.ne', shiftedScore, sub_eq_zero]

/-- For `0 < N`, `0 < scale`, `0 < P i`, `0 < V₁ i` and `0 < V₂ i`, there is a sample `j`
whose raw score is the minimum in row `i` and whose calibrated score is zero. -/
theorem exists_minimum_zero (hs : 0 < scale) (hp : 0 < P i) (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    ∃ j, A i j = rowMinimum hN (A i) ∧ calibratedScore hN A P V₁ V₂ i j scale = 0 := by
  obtain ⟨j, hj⟩ := rowMinimum_attained hN (A i)
  exact ⟨j, hj, (calibratedScore_eq_zero_iff hs hp h₁ h₂).mpr hj⟩

/-- For `0 < N`, `0 < scale`, `0 < P i`, `0 < V₁ i` and `0 < V₂ i`, the calibrated score of
sample `j` is strictly below that of sample `k` in row `i` if and only if `A i j < A i k`.
This compares two samples of the same cell type, not two different rows. -/
theorem calibratedScore_lt_iff (hs : 0 < scale) (hp : 0 < P i) (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) :
    calibratedScore hN A P V₁ V₂ i j scale < calibratedScore hN A P V₁ V₂ i k scale ↔
      A i j < A i k := by
  change (_ ^ P i / (V₁ i * V₂ i) : ℝ) < _ ^ P i / (V₁ i * V₂ i) ↔ _
  rw [div_lt_div_iff_of_pos_right (mul_pos h₁ h₂), Real.rpow_lt_rpow_iff
    (div_nonneg (shiftedScore_nonneg hN A i j) hs.le)
    (div_nonneg (shiftedScore_nonneg hN A i k) hs.le) hp, div_lt_div_iff_of_pos_right hs]
  exact sub_lt_sub_iff_right _

/-- For `0 < N`, adding a real constant `c i` to every sample of each row `i` leaves its
calibrated score matrix unchanged, for any scale, powers and divisors. -/
theorem calibratedScore_add_row_offsets (hN : 0 < N) (A : Matrix (Fin C) (Fin N) ℝ)
    (P V₁ V₂ : Fin C → ℝ) (scale : ℝ) (c : Fin C → ℝ) :
    calibratedScore hN (Matrix.of fun i j ↦ A i j + c i) P V₁ V₂ (scale := scale) =
      calibratedScore hN A P V₁ V₂ (scale := scale) := by
  ext i j
  have hm : rowMinimum hN (fun k ↦ A i k + c i) = rowMinimum hN (A i) + c i :=
    (map_finset_inf' (OrderIso.addRight (c i))
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (A i)).symm
  change ((A i j + c i - rowMinimum hN (fun k ↦ A i k + c i)) / scale) ^ P i / _ =
    ((A i j - rowMinimum hN (A i)) / scale) ^ P i / _
  rw [hm, add_sub_add_right_eq_sub]

/-- For `0 < N`, `0 < scale`, `0 < P i`, `0 < V₁ i`, `0 < V₂ i` and `0 ≤ f`, suppose
`A i j − minₖ A i k = scale * (f * (V₁ i * V₂ i)) ^ (P i)⁻¹`. Then the calibrated score
of `(i, j)` equals `f`. The raw response law is an assumption, not a consequence of fitting. -/
theorem calibratedScore_eq_abundance (hs : 0 < scale) (hp : 0 < P i)
    (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i) {f : ℝ} (hf : 0 ≤ f)
    (hraw : A i j = rowMinimum hN (A i) + scale * (f * (V₁ i * V₂ i)) ^ (P i)⁻¹) :
    calibratedScore hN A P V₁ V₂ i j scale = f := by
  change ((A i j - rowMinimum hN (A i)) / scale) ^ P i / (V₁ i * V₂ i) = f
  rw [hraw, add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne',
    Real.rpow_inv_rpow (mul_nonneg hf (mul_pos h₁ h₂).le) hp.ne',
    mul_div_cancel_right₀ _ (mul_pos h₁ h₂).ne']

/-- For `0 < N`, `0 < V₁ i` and `0 < V₂ i`, if `((A i j − minₖ A i k) / scale) ^ (P i) / V₁ i`
equals `V₂ i`, then the calibrated score of `(i, j)` is `1`. No mixture fraction is assumed. -/
theorem calibratedScore_eq_one_of_reference (h₁ : 0 < V₁ i) (h₂ : 0 < V₂ i)
    (href : (shiftedScore hN A i j / scale) ^ P i / V₁ i = V₂ i) :
    calibratedScore hN A P V₁ V₂ i j scale = 1 := by
  apply (div_eq_iff (mul_pos h₁ h₂).ne').mpr
  rw [one_mul, mul_comm (V₁ i)]
  exact (div_eq_iff h₁.ne').mp href

/-- Write `parent i = none` for a top-level type and `some p` for a child of `p`. The mask at
`(i, j)` is true exactly for `(none, none)`, `(some p, none)` with `j ≠ p`, or `(some p, some q)`
with `p = q`. The spillover matrix consults this directed mask only off the diagonal. -/
def compensationAllowed (parent : Fin C → Option (Fin C)) (i j : Fin C) : Bool :=
  match parent i, parent j with
  | none, none => true
  | none, some _ => false
  | some p, none => decide (j ≠ p)
  | some p, some q => decide (p = q)

/-- Put `rᵢⱼ = R i j / R i i` for a square matrix of reference scores. The spillover entry is
`rᵢᵢ` on the diagonal, `α * min rᵢⱼ (1/2)` at allowed off-diagonal pairs, and `0` otherwise.
The study uses the directed hierarchy mask and `α = 1/2` (the default); the definition accepts
any mask and uses total real division even when `R i i = 0`. -/
noncomputable def spilloverMatrix (R : Matrix (Fin C) (Fin C) ℝ) (allowed : Fin C → Fin C → Bool)
    (α : ℝ := 1 / 2) : Matrix (Fin C) (Fin C) ℝ := Matrix.of fun i j ↦
  if i = j then R i j / R.diag i
  else if allowed i j then α * min (R i j / R.diag i) (1 / 2) else 0

/-- For any mask and `α`, if `0 < R i i`, then the spillover entry at `(i, i)` is `1`. -/
theorem spilloverMatrix_diag (R : Matrix (Fin C) (Fin C) ℝ) (allowed : Fin C → Fin C → Bool)
    (α : ℝ) (i : Fin C) (hi : 0 < R.diag i) : spilloverMatrix R allowed α i i = 1 := by
  simpa only [spilloverMatrix, Matrix.of_apply, ↓reduceIte, Matrix.diag] using div_self hi.ne'

/-- If `0 ≤ α` and every reference entry `R i j` is nonnegative, every entry of the spillover
matrix is nonnegative, for any mask. -/
theorem spilloverMatrix_nonneg (R : Matrix (Fin C) (Fin C) ℝ) (allowed : Fin C → Fin C → Bool)
    {α : ℝ} (hα : 0 ≤ α) (hR : ∀ i j, 0 ≤ R i j) (i j : Fin C) :
    0 ≤ spilloverMatrix R allowed α i j := by
  have hratio := div_nonneg (hR i j) (hR i i)
  simp only [spilloverMatrix, Matrix.of_apply, Matrix.diag]
  split_ifs
  · exact hratio
  · exact mul_nonneg hα (le_min hratio (by norm_num))
  · exact le_rfl

/-- For any real score matrix `T` and any square `K` with `0 ≤ K i k` for all `i, k` and
`K i i = 1` for all `i`, there is a matrix `X` of the same shape as `T` such that each column
`Xⱼ ≥ 0` minimizes `‖K x − Tⱼ‖₂` over `x ≥ 0`. No uniqueness or nonempty-cohort assumption
is needed for this columnwise existence statement. -/
theorem exists_compensatedScores (K : Matrix (Fin C) (Fin C) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hd : ∀ i, K i i = 1) (T : Matrix (Fin C) (Fin N) ℝ) :
    ∃ X : Matrix (Fin C) (Fin N) ℝ, ∀ j, IsSolution K (fun i ↦ T i j) (fun i ↦ X i j) := by
  choose x hx using fun j : Fin N ↦ exists_solution_of_nonneg_unit_diag K hK hd (fun i ↦ T i j)
  exact ⟨Matrix.of fun i j ↦ x j i, hx⟩

end Domains.Biology.Omics.PowerLawEnrichmentCalibration
