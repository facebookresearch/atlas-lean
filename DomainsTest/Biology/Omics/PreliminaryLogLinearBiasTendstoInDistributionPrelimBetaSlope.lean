/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PreliminaryLogLinearBiasTendstoInDistributionPrelimBetaSlope
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for asymptotic normality of a preliminary slope estimator

Two samples with covariate values `1, -1` (design rows `(1, x)`, intercept column `0`) and one
taxon. The least-squares slope row is `(1/2, -1/2)`: it sums to zero, so centering the errors
does not change the slope, and the sandwich slope entry with unit weights is `1/2`. The main
example applies the theorem to a two-covariate, one-taxon model. A balanced design sequence
with rows `(1, (-1)^i)` discharges the design hypotheses for all large `n`, leaving only the
error hypotheses as assumptions. -/

public section

namespace DomainsTest.Biology.Omics.PreliminaryLogLinearBiasTendstoInDistributionPrelimBetaSlope

open Matrix MeasureTheory ProbabilityTheory Filter
open Domains.Biology.Omics.PreliminaryLogLinearBias MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.Omics.PreliminaryLogLinearBiasTendstoInDistributionPrelimBetaSlope
open scoped BigOperators NNReal Topology

/-- The design matrix with rows `(1, 1)` and `(1, -1)`. -/
noncomputable def X2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

theorem X2_intercept : ∀ i, X2 i 0 = 1 := by
  intro i; fin_cases i <;> simp [X2]

theorem gram2_eq : X2ᵀ * X2 = !![2, 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X2, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem gram2_inv : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 / 2, 0; 0, 1 / 2] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem gram2_isUnit : IsUnit (X2ᵀ * X2) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h : (X2ᵀ * X2).det = 4 := by
    rw [Matrix.det_fin_two]
    simp [X2, Matrix.mul_apply, Fin.sum_univ_succ]
    norm_num
  rw [h]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem olsMatrix_X2 :
    olsMatrix X2 = !![1 / 2, 1 / 2; 1 / 2, -1 / 2] := by
  rw [olsMatrix_eq, gram2_eq, gram2_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X2, Matrix.mul_apply, Fin.sum_univ_succ]; norm_num

/-- The slope weights sum to zero: `(1/2) + (-1/2) = 0`. -/
theorem olsRow2_sum : olsMatrix X2 1 0 + olsMatrix X2 1 1 = 0 := by
  have h0 : olsMatrix X2 1 0 = 1 / 2 := by rw [olsMatrix_X2]; simp
  have h1 : olsMatrix X2 1 1 = -1 / 2 := by rw [olsMatrix_X2]; simp
  rw [h0, h1]
  norm_num

/-- The sandwich slope entry with unit weights is `(1/2)^2 + (-1/2)^2 = 1/2`. -/
theorem sandwich_X2 : sandwich X2 ![1, 1] 1 1 = 1 / 2 := by
  rw [sandwich_apply_self, olsMatrix_X2]
  simp [Fin.sum_univ_succ]
  norm_num

/-- Log counts `(3, 1)` for the single taxon. -/
noncomputable def y2 : Fin 2 → Fin 1 → ℝ := fun i _ => ![3, 1] i

theorem meanCenter2_eq : meanCenter ![3, 1] = ![1, -1] := by
  ext i
  fin_cases i <;> simp [meanCenter_apply, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ] <;>
    norm_num

/-- The preliminary slope of the counts `(3, 1)` is `(1/2) * 3 + (-1/2) * 1 = 1`. -/
theorem prelimBeta2_eq : prelimBeta X2 y2 0 1 = 1 := by
  rw [prelimBeta_eq_olsEstimator gram2_isUnit]
  simp only [olsEstimator, olsMatrix_X2, y2]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  norm_num

-- The studentizer is non-degenerate on this design with unit weights.
example : 0 < sandwich X2 ![1, 1] 1 1 := by
  rw [sandwich_X2]
  norm_num

-- The theorem applied to a two-covariate, one-taxon model. Moment and design
-- hypotheses are assumed, not discharged; the point is the conclusion's shape.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : (n : ℕ) → Matrix (Fin n) (Fin 2) ℝ)
    (hk₀ : ∀ n i, X n i 0 = 1) (hX : ∀ᶠ n in atTop, IsUnit ((X n)ᵀ * X n))
    (s : (n : ℕ) → Fin n → ℝ) (c : Fin 1 → ℝ) (b : Fin 1 → Fin 2 → ℝ)
    (e : (n : ℕ) → Ω → Fin n → Fin 1 → ℝ)
    (hindep : ∀ n, iIndepFun (fun i ω => e n ω i 0) μ)
    (hmean : ∀ n i, ∫ ω, e n ω i 0 ∂μ = 0) (η : ℝ) (hη : 0 < η)
    (hLp : ∀ n i, MemLp (fun ω => e n ω i 0) (ENNReal.ofReal (2 + η)) μ)
    (M : ℝ) (hmom : ∀ n i, ∫ ω, |e n ω i 0| ^ (2 + η) ∂μ ≤ M)
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀) (hvar : ∀ n i, σ₀ ≤ variance (fun ω => e n ω i 0) μ)
    (hlead : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ i, olsMatrix (X n) 1 i ^ 2 ≤ ε * ∑ i', olsMatrix (X n) 1 i' ^ 2) :
    TendstoInDistribution
      (fun n ω => (prelimBeta (X n) (sampleCenter (logCount (X n) (s n) c b (e n ω))) 0 1 -
          (b 0 1 + commonShift (X n) (meanCenter (s n)) 1)) /
        Real.sqrt (sandwich (X n) (fun i => variance (fun ω => e n ω i 0) μ) 1 1))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  exact tendstoInDistribution_prelimBeta_slope X 0 hk₀ hX s c b e 0 1 (by decide)
    hindep hmean η hη hLp M hmom σ₀ hσ₀ hvar hlead

/-- Alternating-sign covariate: the balanced design with rows `(1, (-1)^i)`. -/
noncomputable def Xbal : (n : ℕ) → Matrix (Fin n) (Fin 2) ℝ :=
  fun _n i => ![1, (-1 : ℝ) ^ (i : ℕ)]

theorem Xbal_intercept : ∀ n i, Xbal n i 0 = 1 := by
  intro n i
  simp [Xbal]

theorem Xbal_slope (n : ℕ) (i : Fin n) : Xbal n i 1 = (-1 : ℝ) ^ (i : ℕ) := by
  simp [Xbal]

theorem neg_one_pow_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [pow_two, ← pow_add]
  exact Even.neg_one_pow ⟨k, rfl⟩

theorem alt_sum_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with hn | hn
    · rw [ite_eq_left hn, hn.neg_one_pow,
        ite_eq_right (Nat.not_even_iff_odd.mpr hn.add_one)]
      norm_num
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn), hn.neg_one_pow,
        ite_eq_left hn.add_one]
      norm_num

theorem alt_sum_fin (n : ℕ) :
    ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) = if Even n then 0 else 1 := by
  rw [show (∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ)) = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k
    from Fin.sum_univ_eq_sum_range (fun k => (-1 : ℝ) ^ k) n]
  exact alt_sum_range n

theorem gram_bal_zero_zero (n : ℕ) : ((Xbal n)ᵀ * Xbal n) 0 0 = n := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Xbal_intercept, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem gram_bal_one_one (n : ℕ) : ((Xbal n)ᵀ * Xbal n) 1 1 = n := by
  have h1 : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k => by
    rw [← pow_two, neg_one_pow_sq]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Xbal_slope, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem gram_bal_zero_one (n : ℕ) :
    ((Xbal n)ᵀ * Xbal n) 0 1 = ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Xbal_intercept, Xbal_slope, one_mul]

theorem gram_bal_one_zero (n : ℕ) :
    ((Xbal n)ᵀ * Xbal n) 1 0 = ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Xbal_intercept, Xbal_slope, mul_one]

theorem gram_bal (n : ℕ) : (Xbal n)ᵀ * Xbal n
    = !![(n : ℝ), ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ);
      ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ), (n : ℝ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gram_bal_zero_zero, gram_bal_zero_one, gram_bal_one_zero, gram_bal_one_one]

theorem gram_bal_even (n : ℕ) (hne : Even n) :
    (Xbal n)ᵀ * Xbal n = !![(n : ℝ), 0; 0, (n : ℝ)] := by
  rw [gram_bal, alt_sum_fin, ite_eq_left hne]

theorem gram_bal_odd (n : ℕ) (hno : Odd n) :
    (Xbal n)ᵀ * Xbal n = !![(n : ℝ), 1; 1, (n : ℝ)] := by
  rw [gram_bal, alt_sum_fin, ite_eq_right (Nat.not_even_iff_odd.mpr hno)]

theorem gram_bal_inv_even (n : ℕ) (hne : Even n) (hn0 : (n : ℝ) ≠ 0) :
    ((Xbal n)ᵀ * Xbal n)⁻¹ = !![1 / (n : ℝ), 0; 0, 1 / (n : ℝ)] := by
  apply Matrix.inv_eq_left_inv
  rw [gram_bal_even n hne]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp

theorem gram_bal_inv_odd (n : ℕ) (hno : Odd n) (hd0 : (n : ℝ) ^ 2 - 1 ≠ 0) :
    ((Xbal n)ᵀ * Xbal n)⁻¹
      = !![(n : ℝ) / ((n : ℝ) ^ 2 - 1), -1 / ((n : ℝ) ^ 2 - 1);
        -1 / ((n : ℝ) ^ 2 - 1), (n : ℝ) / ((n : ℝ) ^ 2 - 1)] := by
  apply Matrix.inv_eq_left_inv
  rw [gram_bal_odd n hno]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem n_cast_ne_zero (n : ℕ) (hn2 : 2 ≤ n) : (n : ℝ) ≠ 0 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact ne_of_gt hpos

theorem n_sq_sub_one_pos (n : ℕ) (hn2 : 2 ≤ n) : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  linarith

theorem isUnit_bal (n : ℕ) (hn2 : 2 ≤ n) : IsUnit ((Xbal n)ᵀ * Xbal n) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  rcases Nat.even_or_odd n with hne | hno
  · have hdet : ((Xbal n)ᵀ * Xbal n).det = (n : ℝ) ^ 2 := by
      rw [gram_bal_even n hne, Matrix.det_fin_two, pow_two]
      simp
    rw [hdet, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 (n_cast_ne_zero n hn2)
  · have hdet : ((Xbal n)ᵀ * Xbal n).det = (n : ℝ) ^ 2 - 1 := by
      rw [gram_bal_odd n hno, Matrix.det_fin_two, pow_two]
      simp
    rw [hdet, isUnit_iff_ne_zero]
    exact ne_of_gt (n_sq_sub_one_pos n hn2)

theorem hX_bal : ∀ᶠ n in atTop, IsUnit ((Xbal n)ᵀ * Xbal n) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact isUnit_bal n hn

theorem olsMatrix_bal_one_even (n : ℕ) (i : Fin n) (hne : Even n) (hn2 : 2 ≤ n) :
    olsMatrix (Xbal n) 1 i = (-1 : ℝ) ^ (i : ℕ) / (n : ℝ) := by
  rw [olsMatrix_eq, gram_bal_inv_even n hne (n_cast_ne_zero n hn2)]
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, Xbal_intercept,
    Xbal_slope]
  ring

theorem olsMatrix_bal_one_odd (n : ℕ) (i : Fin n) (hno : Odd n) (hn2 : 2 ≤ n) :
    olsMatrix (Xbal n) 1 i
      = ((n : ℝ) * (-1 : ℝ) ^ (i : ℕ) - 1) / ((n : ℝ) ^ 2 - 1) := by
  rw [olsMatrix_eq, gram_bal_inv_odd n hno (ne_of_gt (n_sq_sub_one_pos n hn2))]
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, Xbal_intercept,
    Xbal_slope]
  ring

theorem olsSq_bal_even (n : ℕ) (i : Fin n) (hne : Even n) (hn2 : 2 ≤ n) :
    olsMatrix (Xbal n) 1 i ^ 2 = 1 / (n : ℝ) ^ 2 := by
  rw [olsMatrix_bal_one_even n i hne hn2, div_pow, neg_one_pow_sq]

theorem sumSq_bal_even (n : ℕ) (hne : Even n) (hn2 : 2 ≤ n) :
    ∑ i, olsMatrix (Xbal n) 1 i ^ 2 = 1 / (n : ℝ) := by
  have hX : IsUnit ((Xbal n)ᵀ * Xbal n) := isUnit_bal n hn2
  have h := congrFun (congrFun (olsMatrix_mul_transpose hX) 1) 1
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply] at h
  have hsq : (∑ i, olsMatrix (Xbal n) 1 i ^ 2)
      = ∑ i, olsMatrix (Xbal n) 1 i * olsMatrix (Xbal n) 1 i :=
    Finset.sum_congr rfl fun i _ => pow_two _
  rw [hsq, h, gram_bal_inv_even n hne (n_cast_ne_zero n hn2)]
  simp

theorem sumSq_bal_odd (n : ℕ) (hno : Odd n) (hn2 : 2 ≤ n) :
    ∑ i, olsMatrix (Xbal n) 1 i ^ 2 = (n : ℝ) / ((n : ℝ) ^ 2 - 1) := by
  have hX : IsUnit ((Xbal n)ᵀ * Xbal n) := isUnit_bal n hn2
  have h := congrFun (congrFun (olsMatrix_mul_transpose hX) 1) 1
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply] at h
  have hsq : (∑ i, olsMatrix (Xbal n) 1 i ^ 2)
      = ∑ i, olsMatrix (Xbal n) 1 i * olsMatrix (Xbal n) 1 i :=
    Finset.sum_congr rfl fun i _ => pow_two _
  rw [hsq, h, gram_bal_inv_odd n hno (ne_of_gt (n_sq_sub_one_pos n hn2))]
  simp

theorem olsSq_le_bal_odd (n : ℕ) (i : Fin n) (hno : Odd n) (hn3 : 3 ≤ n) :
    olsMatrix (Xbal n) 1 i ^ 2 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  rw [olsMatrix_bal_one_odd n i hno hn2]
  have h1 : (n : ℝ) - 1 ≠ 0 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact ne_of_gt hpos
  have h2 : (n : ℝ) + 1 ≠ 0 := by
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    exact ne_of_gt hpos
  have hd : ((n : ℝ) ^ 2 - 1) = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
  rcases Nat.even_or_odd (i : ℕ) with hie | hio
  · rw [hie.neg_one_pow]
    have e1 : ((n : ℝ) * 1 - 1) / ((n : ℝ) ^ 2 - 1) = 1 / ((n : ℝ) + 1) := by
      rw [hd, div_eq_div_iff (mul_ne_zero h1 h2) h2]
      ring
    rw [e1]
    have hle : (0 : ℝ) < (n : ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hle2 : (n : ℝ) - 1 ≤ (n : ℝ) + 1 := by
      have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
      linarith
    have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by
        have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
        linarith
      exact le_of_lt (one_div_pos.mpr hpos)
    have hdiv2 : (1 : ℝ) / ((n : ℝ) - 1) ^ 2 = (1 / ((n : ℝ) - 1)) ^ 2 := by
      rw [div_pow, one_pow]
    rw [hdiv2]
    exact pow_le_pow_left₀ hnn (one_div_le_one_div_of_le hle hle2) 2
  · rw [hio.neg_one_pow]
    have e2 : ((n : ℝ) * -1 - 1) / ((n : ℝ) ^ 2 - 1) = -1 / ((n : ℝ) - 1) := by
      rw [hd, div_eq_div_iff (mul_ne_zero h1 h2) h1]
      ring
    rw [e2, div_pow, Even.neg_one_pow even_two]

theorem hlead_bal : ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ i, olsMatrix (Xbal n) 1 i ^ 2 ≤ ε * ∑ i', olsMatrix (Xbal n) 1 i' ^ 2 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 / ε) + 3)] with n hn
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have h2ε : (2 : ℝ) / ε ≤ n := by
    have h1 : (2 : ℝ) / ε ≤ Nat.ceil (2 / ε) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 / ε) + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : ((Nat.ceil (2 / ε) : ℕ) : ℝ) ≤ ((Nat.ceil (2 / ε) + 3 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    exact h1.trans (h3.trans h2)
  have hεn : (2 : ℝ) ≤ ε * n := by
    have h := (div_le_iff₀ hε).mp h2ε
    rwa [mul_comm] at h
  intro i
  rcases Nat.even_or_odd n with hne | hno
  · rw [olsSq_bal_even n i hne hn2, sumSq_bal_even n hne hn2]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    rw [div_le_iff₀ (pow_pos hn_pos 2)]
    have e : ε * (1 / (n : ℝ)) * (n : ℝ) ^ 2 = ε * n := by
      field_simp
    rw [e]
    linarith [hεn]
  · have hB := olsSq_le_bal_odd n i hno hn3
    rw [sumSq_bal_odd n hno hn2]
    refine le_trans hB ?_
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hd0 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := n_sq_sub_one_pos n hn2
    rw [div_le_iff₀ (pow_pos hn1 2)]
    have key : (n : ℝ) + 1 ≤ ε * (n : ℝ) * ((n : ℝ) - 1) := by
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have g1 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) - 1) := by linarith
      have g2 : (2 : ℝ) * ((n : ℝ) - 1) ≤ (ε * n) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hεn (le_of_lt hn1)
      linarith [g1, g2]
    have hd_eq : ((n : ℝ) ^ 2 - 1) = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
    have hle : ((n : ℝ) ^ 2 - 1) ≤ (ε * (n : ℝ)) * ((n : ℝ) - 1) ^ 2 := by
      rw [hd_eq]
      have hmul := mul_le_mul_of_nonneg_left key (le_of_lt hn1)
      have hring : ((n : ℝ) - 1) * (ε * (n : ℝ) * ((n : ℝ) - 1))
          = (ε * (n : ℝ)) * ((n : ℝ) - 1) ^ 2 := by ring
      rwa [hring] at hmul
    have ering : (ε * ((n : ℝ) / ((n : ℝ) ^ 2 - 1))) * ((n : ℝ) - 1) ^ 2
        = ((ε * (n : ℝ)) * ((n : ℝ) - 1) ^ 2) / ((n : ℝ) ^ 2 - 1) := by ring
    rw [ering, le_div_iff₀ hd0, one_mul]
    exact hle

-- The theorem on the balanced design sequence. The design hypotheses are discharged
-- above; only the error hypotheses remain as assumptions.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : (n : ℕ) → Fin n → ℝ) (c : Fin 1 → ℝ) (b : Fin 1 → Fin 2 → ℝ)
    (e : (n : ℕ) → Ω → Fin n → Fin 1 → ℝ)
    (hindep : ∀ n, iIndepFun (fun i ω => e n ω i 0) μ)
    (hmean : ∀ n i, ∫ ω, e n ω i 0 ∂μ = 0) (η : ℝ) (hη : 0 < η)
    (hLp : ∀ n i, MemLp (fun ω => e n ω i 0) (ENNReal.ofReal (2 + η)) μ)
    (M : ℝ) (hmom : ∀ n i, ∫ ω, |e n ω i 0| ^ (2 + η) ∂μ ≤ M)
    (σ₀ : ℝ) (hσ₀ : 0 < σ₀) (hvar : ∀ n i, σ₀ ≤ variance (fun ω => e n ω i 0) μ) :
    TendstoInDistribution
      (fun n ω => (prelimBeta (Xbal n) (sampleCenter (logCount (Xbal n) (s n) c b (e n ω))) 0 1 -
          (b 0 1 + commonShift (Xbal n) (meanCenter (s n)) 1)) /
        Real.sqrt (sandwich (Xbal n) (fun i => variance (fun ω => e n ω i 0) μ) 1 1))
      atTop id (fun _ => μ) (gaussianReal 0 1) := by
  exact tendstoInDistribution_prelimBeta_slope Xbal 0 Xbal_intercept hX_bal s c b e 0 1
    (by decide) hindep hmean η hη hLp M hmom σ₀ hσ₀ hvar hlead_bal

end DomainsTest.Biology.Omics.PreliminaryLogLinearBiasTendstoInDistributionPrelimBetaSlope
