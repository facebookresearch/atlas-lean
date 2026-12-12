/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.GaussianQuadrature
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks for Gaussian and interpolatory quadrature on `[-1,1]` -/

open MeasureTheory MetaMathlibExt Polynomial Set
open scoped Interval

namespace MathlibExtTest.Analysis.Numerical.GaussianQuadrature

noncomputable section

private def W : QuadratureWeight (-1) 1 := QuadratureWeight.one (by norm_num)

private theorem moment (k : ℕ) :
    W.weightedIntegral (fun x => x ^ k) = (1 - (-1 : ℝ) ^ (k + 1)) / (k + 1) := by
  rw [W.weightedIntegral_eq_setIntegral _ (fun _ => 1) (fun _ => rfl)]
  simp only [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow, one_pow]

private theorem polyMoment (k : ℕ) :
    W.polynomialIntegral ((X : Polynomial ℝ) ^ k) =
      (1 - (-1 : ℝ) ^ (k + 1)) / (k + 1) := by
  change W.weightedIntegral (fun x => ((X : Polynomial ℝ) ^ k).eval x) = _
  simpa only [eval_X_pow] using moment k

private def s : ℝ := 1 / Real.sqrt 3

private theorem s_pos : 0 < s := div_pos one_pos (Real.sqrt_pos.2 (by norm_num))

private theorem s_sq : s ^ 2 = 1 / 3 := by
  rw [s, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private theorem s_lt_one : s < 1 := by nlinarith [s_sq, sq_nonneg s]

private def gauss : QuadratureRule (-1) 1 2 where
  node := ![-s, s]
  node_mem i := by
    have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases h i with rfl | rfl
    · change (-1 : ℝ) ≤ -s ∧ -s ≤ 1
      exact ⟨by linarith [s_lt_one], by linarith [s_pos]⟩
    · change (-1 : ℝ) ≤ s ∧ s ≤ 1
      exact ⟨by linarith [s_pos], s_lt_one.le⟩
  coeff _ := 1

-- Use twice P₂, deliberately nonmonic, to exercise normalization in the general proof.
private def q : Polynomial ℝ := C 3 * X ^ 2 - 1

private theorem q_degree : q.natDegree = 2 := by
  have h : (C (3 : ℝ) * X ^ 2).natDegree = 2 := natDegree_C_mul_X_pow _ _ (by norm_num)
  unfold q
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h, natDegree_one]; decide), h]

private theorem q_roots (i : Fin 2) : q.eval (gauss.node i) = 0 := by
  fin_cases i <;> norm_num [q, gauss] <;> nlinarith [s_sq]

private theorem q_orthogonal : W.IsOrthogonalThrough 1 q := by
  have h0 : W.polynomialIntegral q = 0 := by
    have h2 := polyMoment 2
    have h0 := polyMoment 0
    norm_num at h2 h0
    simp only [q, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    linarith
  have h1 : W.polynomialIntegral (q * X) = 0 := by
    have h3 := polyMoment 3
    have h1 := polyMoment 1
    norm_num at h3 h1
    rw [q, sub_mul, one_mul, mul_assoc, ← pow_succ]
    simp only [map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    linarith
  intro p hp
  have he : p = C (p.coeff 0) + C (p.coeff 1) * X := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
    simp [Finset.sum_range_succ]
  have hdecomp : q * p = p.coeff 0 • q + p.coeff 1 • (q * X) := by
    conv_lhs => rw [he]
    simp only [smul_eq_C_mul]
    ring
  rw [hdecomp, map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero]

private theorem gauss_linear : gauss.ExactUpTo W 1 := by
  apply (gauss.exactUpTo_iff_moments W).2
  intro k hk
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> rw [moment] <;>
    norm_num [QuadratureRule.eval, gauss, Fin.sum_univ_two]

private theorem node_inj : Function.Injective gauss.node := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · change -s = s at hij
    linarith [s_pos]
  · change s = -s at hij
    linarith [s_pos]
  · rfl

-- Both coefficients are exactly the built-in Lagrange weights, not just fitting the theorem.
example (i : Fin 2) : gauss.lagrangeWeight W i = 1 :=
  ((gauss.exactUpTo_iff_lagrangeWeight W node_inj).1 gauss_linear i).symm

-- A genuine Gaussian rule gives cubic exactness through the assigned theorem.
example : gauss.ExactUpTo W 3 := by
  apply gauss.exactUpTo_of_isGaussian W (n := 1)
  refine ⟨node_inj, fun i => ?_, (gauss.exactUpTo_iff_lagrangeWeight W node_inj).1 gauss_linear,
    q, q_degree, q_orthogonal, q_roots⟩
  fin_cases i
  · change (-1 : ℝ) < -s ∧ -s < 1
    exact ⟨by linarith [s_lt_one], by linarith [s_pos]⟩
  · change (-1 : ℝ) < s ∧ s < 1
    exact ⟨by linarith [s_pos], s_lt_one⟩

-- The first missing moment is quartic: `2/9`, as opposed to the integral `2/5`.
example : ¬ gauss.ExactUpTo W 4 := by
  intro h
  have hv := (gauss.exactUpTo_iff_moments W).1 h 4 le_rfl
  rw [moment] at hv
  have hs : s ^ 4 = (1 / 3 : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, s_sq]
  have hn : (-s) ^ 4 = s ^ 4 := by ring
  norm_num [QuadratureRule.eval, gauss, Fin.sum_univ_two, hn, hs] at hv

private theorem unweighted_moment {a b : ℝ} (hab : a < b) (k : ℕ) :
    (QuadratureWeight.one hab).weightedIntegral (fun x => x ^ k) =
      (b ^ (k + 1) - a ^ (k + 1)) / (k + 1) := by
  rw [(QuadratureWeight.one hab).weightedIntegral_eq_setIntegral _ (fun _ => 1) (fun _ => rfl)]
  simp only [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le, integral_pow]

-- On any nondegenerate interval the integrated basis yields the trapezoidal coefficients.
example (a b : ℝ) (hab : a < b) :
    let T : QuadratureRule a b 2 := {
      node := ![a, b]
      node_mem := fun i => by fin_cases i <;> simp [hab.le]
      coeff := fun _ => (b - a) / 2 }
    ∀ i, T.coeff i = T.lagrangeWeight (QuadratureWeight.one hab) i := by
  intro T
  have hinj : Function.Injective T.node := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [T, hab.ne, hab.ne']
  apply (T.exactUpTo_iff_lagrangeWeight (QuadratureWeight.one hab) hinj).1
  apply (T.exactUpTo_iff_moments (QuadratureWeight.one hab)).2
  intro k hk
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> rw [unweighted_moment hab] <;>
    norm_num [QuadratureRule.eval, T, Fin.sum_univ_two] <;> ring

-- The integrated basis at the endpoints and midpoint yields Simpson's coefficients.
example (a b : ℝ) (hab : a < b) :
    let T : QuadratureRule a b 3 := {
      node := ![a, (a + b) / 2, b]
      node_mem := fun i => by
        have h : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
        rcases h i with rfl | rfl | rfl
        · exact ⟨le_rfl, hab.le⟩
        · change a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b
          constructor <;> linarith only [hab]
        · exact ⟨hab.le, le_rfl⟩
      coeff := fun i => (b - a) / 6 * (![1, 4, 1] : Fin 3 → ℝ) i }
    ∀ i, T.coeff i = T.lagrangeWeight (QuadratureWeight.one hab) i := by
  intro T
  have hinj : Function.Injective T.node := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; dsimp [T] at h; linarith only [h, hab])
  apply (T.exactUpTo_iff_lagrangeWeight (QuadratureWeight.one hab) hinj).1
  apply (T.exactUpTo_iff_moments (QuadratureWeight.one hab)).2
  intro k hk
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rw [unweighted_moment hab] <;>
    norm_num [QuadratureRule.eval, T, Fin.sum_univ_three] <;> ring

end
end MathlibExtTest.Analysis.Numerical.GaussianQuadrature
