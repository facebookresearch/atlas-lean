/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability

/-!
# Standardization by the sample standard deviation

Unlike `MathlibExt.Probability.FiniteProbability.standardize`, these z-scores use
Bessel's correction: the sum of squared deviations is divided by `n − 1`, not `n`, so they are
`√((n − 1) / n)` times the standardization (`sampleZScore_eq_mul_standardize`).
A matrix is treated as one sample indexed by row-column pairs.
-/

@[expose] public section

namespace MathlibExt.Probability.FiniteProbability

variable {ι : Type*} [Fintype ι]

/-- The sample z-score `(xᵢ − x̄) / s`, where `s` is the square root of the variance
with divisor `n − 1`. If `s = 0`, every score is zero, including for a singleton. -/
noncomputable def sampleZScore (x : ι → ℝ) (i : ι) : ℝ :=
  (x i - sampleMean x) / √(sampleVarUnbiased x)

/-- Standardize all entries of a finite matrix with one mean and one sample deviation,
using divisor `rows · columns − 1`, not a separate deviation per row or column. -/
noncomputable def sampleZScoreMatrix {κ : Type*} [Fintype κ] (B : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ sampleZScore (Function.uncurry B) (i, j)

/-- Adding a common offset leaves every sample z-score unchanged, even at zero variance. -/
theorem sampleZScore_add_const (x : ι → ℝ) (c : ℝ) :
    sampleZScore (fun i ↦ x i + c) = sampleZScore x := by
  funext i
  let : Nonempty ι := ⟨i⟩
  have hm : sampleMean (fun j ↦ x j + c) = sampleMean x + c := by
    simpa only [one_mul, add_comm c] using sampleMean_affine x c 1
  simp only [sampleZScore, sampleVarUnbiased_eq_sum_div, hm, add_sub_add_right_eq_sub]

/-- Constant data have zero sample z-scores, including for a singleton. -/
theorem sampleZScore_const (c : ℝ) : sampleZScore (fun _ : ι ↦ c) = 0 := by
  funext i
  let : Nonempty ι := ⟨i⟩
  have hm : sampleMean (fun _ : ι ↦ c) = c := by
    simpa using sampleMean_affine (fun _ : ι ↦ 0) c 0
  simp [sampleZScore, hm]

/-- Multiplying all observations by the same positive factor leaves their sample z-scores
unchanged. This includes samples whose deviation is zero. -/
theorem sampleZScore_const_mul (x : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    sampleZScore (fun i ↦ a * x i) = sampleZScore x := by
  have hm : sampleMean (fun i ↦ a * x i) = a * sampleMean x := by
    simp only [sampleMean_eq_sum_div, ← Finset.mul_sum, mul_div_assoc]
  have hv : sampleVarUnbiased (fun i ↦ a * x i) = a ^ 2 * sampleVarUnbiased x := by
    simp only [sampleVarUnbiased_eq_sum_div, hm, ← mul_sub, mul_pow, ← Finset.mul_sum,
      mul_div_assoc]
  funext i
  rw [sampleZScore, hm, hv, ← mul_sub, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    mul_div_mul_left _ _ ha.ne']
  rfl

-- The sample z-score with divisor `n - 1` is `√((n - 1) / n)` times `standardize`, the z-score with
-- divisor `n`, with no hypothesis: for data of variance `0`, a singleton included, both are `0`.
theorem sampleZScore_eq_mul_standardize (x : ι → ℝ) (i : ι) :
    sampleZScore x i = √((Fintype.card ι - 1) / Fintype.card ι) * standardize x i := by
  rcases eq_or_ne (sampleVar x) 0 with h | h
  · simp [sampleZScore, standardize, sub_sampleMean_eq_zero_of_sampleVar_eq_zero h i]
  rw [sampleZScore, standardize, sampleVarUnbiased_eq_mul_sampleVar]
  rcases eq_or_ne ((Fintype.card ι : ℝ) - 1) 0 with h1 | h1
  · simp [h1]
  have : Nonempty ι := ⟨i⟩
  have hG : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1' : 0 < (Fintype.card ι : ℝ) - 1 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
  have hs : 0 < sampleVar x := lt_of_le_of_ne (by unfold sampleVar; positivity) (Ne.symm h)
  have hq : 0 < (Fintype.card ι : ℝ) / (Fintype.card ι - 1) := by positivity
  have hinv : ((Fintype.card ι : ℝ) - 1) / Fintype.card ι =
      ((Fintype.card ι : ℝ) / (Fintype.card ι - 1))⁻¹ := (inv_div _ _).symm
  rw [Real.sqrt_mul hq.le, hinv, Real.sqrt_inv]
  have : √((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have : √(sampleVar x) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp

end MathlibExt.Probability.FiniteProbability
