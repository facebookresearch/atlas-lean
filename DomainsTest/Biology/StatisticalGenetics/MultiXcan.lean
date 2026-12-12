/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MultiXcan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the MultiXcan F statistic

A single tissue with a centered column, where the $F$ statistic is $2$ and, under the null
hypothesis with Gaussian errors, has Snedecor's $F$ distribution with $1$ and $2$ degrees of
freedom; a zero matrix, where no component is retained and the statistic is $0$; and two
standardized tissues for three individuals, with $D = 2 I_2$ and the joint estimate from the
marginal ones.
-/

namespace DomainsTest.Biology.StatisticalGenetics.MultiXcan

open Matrix MeasureTheory ProbabilityTheory Domains.Biology.StatisticalGenetics.MultiXcan
  MathlibExt.Probability.Statistics.LinearModel

/-- One tissue: the column $t = (1, -1, 1, -1)$, the phenotype $y = (2, 0, 1, 1)$. -/
def T₁ : Matrix (Fin 4) (Fin 1) ℝ := !![1; -1; 1; -1]

/-- The phenotype of the one-tissue example. -/
def y₁ : Fin 4 → ℝ := ![2, 0, 1, 1]

/-- The one eigenvalue of $t^\top t$ is $t \cdot t = 4$. -/
theorem eigval_T₁ : eigval T₁ 0 = 4 := by
  have h := (transpose_mul_self_isHermitian T₁).trace_eq_sum_eigenvalues
  simp only [Fin.sum_univ_one, RCLike.ofReal_real_eq_id, id] at h
  rw [eigval, ← h]
  simp [T₁, trace, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- The column of the one-tissue example sums to $0$. -/
theorem sum_col_T₁ : ∀ l, ∑ m, T₁ m l = 0 := fun l => by
  fin_cases l
  simp [T₁, Fin.sum_univ_four]

/-- The one component of the one-tissue example is retained. -/
theorem retained_T₁ : retained T₁ = {0} := by
  ext i
  fin_cases i
  simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.zero_eta]
  refine ⟨fun _ => trivial, fun _ j => ?_⟩
  fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, eigval_T₁]
  norm_num

/-- With one centered tissue, the component is retained and $F = 2$: here
$\mathrm{RSS}_0 = 2$, $(t \cdot y)^2/(t \cdot t) = 1$, $\mathrm{RSS}_1 = 1$, $k = 1$ and
$n - k - 1 = 2$. -/
theorem fStatistic_T₁ : fStatistic T₁ y₁ = 2 := by
  have hcol := sum_col_T₁
  have hev := eigval_T₁
  have hR := retained_T₁
  -- `s₀ = v₀₀ t`, so `(s₀ ⬝ᵥ y)² = v₀₀² (t ⬝ᵥ y)² = 4 v₀₀²` and `s₀ ⬝ᵥ s₀ = 4 v₀₀² = λ₀ = 4`.
  have hs : score T₁ 0 = eigvec T₁ 0 0 • ![1, -1, 1, -1] := by
    funext m
    fin_cases m <;> simp [score, T₁, mulVec, dotProduct]
  have hss := (score_dotProduct T₁).1 0 0
  simp only [ite_true, hev, hs, smul_dotProduct, dotProduct_smul] at hss
  have hv : eigvec T₁ 0 0 * eigvec T₁ 0 0 = 1 := by
    have : (![1, -1, 1, -1] : Fin 4 → ℝ) ⬝ᵥ ![1, -1, 1, -1] = 4 := by
      simp [dotProduct, Fin.sum_univ_four]
      norm_num
    rw [this, smul_eq_mul, smul_eq_mul] at hss
    linarith
  have hsy : (score T₁ 0 ⬝ᵥ y₁) ^ 2 = 4 := by
    rw [hs, smul_dotProduct, smul_eq_mul]
    have : (![1, -1, 1, -1] : Fin 4 → ℝ) ⬝ᵥ y₁ = 2 := by
      simp [dotProduct, y₁, Fin.sum_univ_four]
    rw [this]
    nlinarith [hv]
  obtain ⟨h0, h1⟩ := rss_eq T₁ y₁
  obtain ⟨hR1, hF⟩ := h1 hcol
  have hRSS0 : rssDesign (interceptDesign (n := 4)) y₁ = 2 := by
    rw [h0]
    simp [y₁, Fin.sum_univ_four]
    norm_num
  have hsum : ∑ i ∈ retained T₁, (score T₁ i ⬝ᵥ y₁) ^ 2 / eigval T₁ i = 1 := by
    rw [hR, Finset.sum_singleton, hsy, hev]
    norm_num
  have hcard : (retained T₁).card = 1 := by
    rw [hR]
    rfl
  rw [hsum, hRSS0] at hR1
  rw [hsum, hcard, hR1] at hF
  rw [hF]
  norm_num

/-- With one centered tissue and $n = 4$, under the null hypothesis $y = a\mathbf 1 + \varepsilon$
with standard Gaussian errors, the statistic has Snedecor's $F$ distribution with $1$ and $2$
degrees of freedom. -/
theorem hasLaw_fStatistic_T₁ (a : ℝ) :
    HasLaw (fun ε : Fin 4 → ℝ => fStatistic T₁ (fun m => a + ε m)) (snedecorFMeasure 1 2)
      (Measure.pi fun _ : Fin 4 => gaussianReal 0 1) := by
  have hcard : (retained T₁).card = 1 := by
    rw [retained_T₁]
    rfl
  have h := hasLaw_fStatistic (μ := Measure.pi fun _ : Fin 4 => gaussianReal 0 1) (ε := id)
    sum_col_T₁ (by rw [hcard]; norm_num) (by rw [hcard]; norm_num) a one_pos
    (by simp)
  rw [hcard] at h
  exact h

/-- With $T = 0$, every eigenvalue is $0$, no component is retained, and $F = 0$. -/
theorem fStatistic_zero (y : Fin 3 → ℝ) : fStatistic (0 : Matrix (Fin 3) (Fin 2) ℝ) y = 0 := by
  have h0 : eigval (0 : Matrix (Fin 3) (Fin 2) ℝ) = 0 := by
    funext i
    have := ((transpose_mul_self_isHermitian
      (0 : Matrix (Fin 3) (Fin 2) ℝ)).eigenvalues_eq_zero_iff).2 (by simp)
    exact congrFun this i
  have hR : (retained (0 : Matrix (Fin 3) (Fin 2) ℝ)).card = 0 := by
    rw [Finset.card_eq_zero]
    ext i
    simp [retained, h0]
  simp [fStatistic, nestedFStatistic, Fintype.card_option, hR]

/-- Two standardized tissues for three individuals: the columns $(1, 0, -1)$ and $(0, 1, -1)$. -/
def T₂ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; -1, -1]

/-- The phenotype of the two-tissue example. -/
def y₂ : Fin 3 → ℝ := ![1, 2, 3]

/-- $T^\top T = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
theorem gram_T₂ : T₂ᵀ * T₂ = !![2, 1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- The inverse of $T^\top T$. -/
theorem inv_gram_T₂ : (T₂ᵀ * T₂)⁻¹ = !![2 / 3, -1 / 3; -1 / 3, 2 / 3] := by
  rw [gram_T₂]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Each column has sum of squares $n - 1 = 2$, so $D = 2 I_2$; the marginal estimates are
$\hat\gamma = (-1, -1/2)$, and the joint estimate is
$\hat g = (T^\top T)^{-1} D \hat\gamma = (-1, 0)$, the only least-squares estimate. -/
theorem jointEstimate_T₂ :
    diagonal (fun j => (T₂ᵀ * T₂) j j) = (2 : ℝ) • 1 ∧
      (fun j => (T₂ᵀ *ᵥ y₂) j / (T₂ᵀ * T₂) j j) = ![-1, -1 / 2] ∧
      olsEstimator T₂ y₂ = ![-1, 0] ∧
      Cslib.MachineLearning.LeastSquares.rssMinimizers T₂ y₂ = {![-1, 0]} := by
  have hD := ((marginalEstimate T₂ y₂).2.2.2 fun j => by
    fin_cases j <;> simp [T₂, Fin.sum_univ_three] <;> norm_num)
  have hg : olsEstimator T₂ y₂ = ![-1, 0] := by
    rw [olsEstimator, olsMatrix_eq, ← mulVec_mulVec, inv_gram_T₂]
    funext j
    fin_cases j <;> simp [T₂, y₂, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num
  have hdet : IsUnit (T₂ᵀ * T₂).det := by
    rw [gram_T₂, isUnit_iff_ne_zero, det_fin_two_of]
    norm_num
  refine ⟨by rw [hD]; norm_num, ?_, hg, by rw [(marginalEstimate T₂ y₂).2.1 hdet, hg]⟩
  funext j
  rw [gram_T₂]
  fin_cases j <;> simp [T₂, y₂, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end DomainsTest.Biology.StatisticalGenetics.MultiXcan
