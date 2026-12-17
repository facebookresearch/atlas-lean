/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SignConditionNumberDecay
import MathlibExt.Analysis.InnerProductSpace.KantorovichInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # An odd-order obstruction to sign-matrix conditioning

Two sign columns in odd dimension agree and disagree in unequal numbers of coordinates.
Their sum and difference force an order-dependent gap between the extreme singular values.
The gap on odd orders suffices for the upper bound on the all-orders decay exponent.
-/

public section

namespace Matrix.SignConditionNumber

open Filter Finset WithLp
open scoped InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.KantorovichInequality

private lemma singular_bounds {n : ℕ} (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    T.singularValues (n - 1) ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 ∧
      ‖T x‖ ^ 2 ≤ T.singularValues 0 ^ 2 * ‖x‖ ^ 2 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let H := T.isSymmetric_adjoint_comp_self
  have hq := rayleigh_eq_weighted_sum H hd x
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hq
  rw [hq, ← sum_weights_eq_norm_sq H hd x, Finset.mul_sum, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i hi <;> rw [← T.sq_singularValues_fin hd i]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (T.singularValues_nonneg _)
      (T.singularValues_antitone (show i.val ≤ n - 1 by omega)) 2) (sq_nonneg _)
  · rw [mul_comm (T.singularValues 0 ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (T.singularValues_nonneg _)
      (T.singularValues_antitone (Nat.zero_le _)) 2) (sq_nonneg _)

private lemma sign_pair {n : ℕ} (A : SignMatrix n) (i j : Fin n) (hij : i ≠ j) :
    let T := toEuclideanLin A.realize
    let k := (univ.filter fun l ↦ A l i = A l j).card
    (T.singularValues (n - 1) ^ 2 ≤ 2 * k ∧ (2 : ℝ) * k ≤ T.singularValues 0 ^ 2) ∧
      (T.singularValues (n - 1) ^ 2 ≤ 2 * ((n : ℝ) - k) ∧
        2 * ((n : ℝ) - k) ≤ T.singularValues 0 ^ 2) := by
  let T := toEuclideanLin A.realize
  let e (i : Fin n) : EuclideanSpace ℝ (Fin n) := toLp 2 (Pi.single i 1)
  have he (i : Fin n) : ‖e i‖ ^ 2 = 1 := by
    simp [e]
  have hperp : inner ℝ (e i) (e j) = 0 := by
    simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply, hij]
  have hp : ‖e i + e j‖ ^ 2 = 2 := by rw [norm_add_sq_real, he, he, hperp]; norm_num
  have hm : ‖e i - e j‖ ^ 2 = 2 := by rw [norm_sub_sq_real, he, he, hperp]; norm_num
  have hTe (i l : Fin n) : T (e i) l = A.realize l i := by simp [T, e, toLpLin_apply]
  have hnorm (c : Fin n) : ‖T (e c)‖ ^ 2 = n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsq (l : Fin n) : (T (e c) l) ^ 2 = 1 := by
      rw [hTe]; rcases A.realize_entries l c with h | h <;> rw [h] <;> norm_num
    simp [hsq]
  let k := (univ.filter fun l ↦ A l i = A l j).card
  have hplus : ‖T (e i + e j)‖ ^ 2 = 4 * k := by
    rw [map_add, EuclideanSpace.real_norm_sq_eq]
    have hx (l : Fin n) : (T (e i) l + T (e j) l) ^ 2 = if A l i = A l j then 4 else 0 := by
      rw [hTe, hTe]; cases hi : A l i <;> cases hj : A l j <;> norm_num [SignMatrix.realize, hi, hj]
    simp only [PiLp.add_apply, hx, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    dsimp [k]; ring
  have hminus : ‖T (e i - e j)‖ ^ 2 = 4 * ((n : ℝ) - k) := by
    have h := parallelogram_law_with_norm_mul ℝ (T (e i)) (T (e j))
    rw [map_add] at hplus
    rw [map_sub]; nlinarith [hnorm i, hnorm j]
  obtain ⟨h₁, h₂⟩ := singular_bounds T (e i + e j)
  obtain ⟨h₃, h₄⟩ := singular_bounds T (e i - e j)
  rw [hp, hplus] at h₁ h₂
  rw [hm, hminus] at h₃ h₄
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **A finite lower bound for the minimum condition number in odd order.**
For odd $n\ge 3$, the least spectral condition number of a real $n\times n$ sign matrix
is at least $\sqrt{(n+1)/(n-1)}$.

Source: B. Alexeev, J. Jasper and D. G. Mixon, *Asymptotically optimal approximate Hadamard
matrices*, arXiv:2511.14653v2, §3, Lemmas 7–8 and the proof of Theorem 6, pp. 5–6
(https://arxiv.org/pdf/2511.14653v2), for parity of sign-column inner products in odd dimension
and comparison with principal Gram submatrices. The explicit two-column bound for every odd
$n\ge 3$ is derived here. -/
theorem sqrt_ratio_le_minimumConditionNumber_of_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    ENNReal.ofReal (Real.sqrt (((n : ℝ) + 1) / (n - 1))) ≤
      minimumConditionNumber ⟨n, by omega⟩ := by
  obtain ⟨A, hA⟩ := minimumConditionNumber_attained ⟨n, by omega⟩
  rw [hA]
  let T := toEuclideanLin A.realize
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  let k := (univ.filter fun l ↦ A l i = A l j).card
  obtain ⟨⟨hp₁, hp₂⟩, hm₁, hm₂⟩ := sign_pair A i j hij
  change T.singularValues (n - 1) ^ 2 ≤ 2 * (k : ℝ) at hp₁
  change 2 * (k : ℝ) ≤ T.singularValues 0 ^ 2 at hp₂
  change T.singularValues (n - 1) ^ 2 ≤ 2 * ((n : ℝ) - k) at hm₁
  change 2 * ((n : ℝ) - k) ≤ T.singularValues 0 ^ 2 at hm₂
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  -- One of the two counts exceeds half the order, and the other falls short.
  obtain ⟨hs, ht⟩ : T.singularValues (n - 1) ^ 2 ≤ (n : ℝ) - 1 ∧
      (n : ℝ) + 1 ≤ T.singularValues 0 ^ 2 := by
    obtain ⟨q, hq⟩ := ho
    by_cases hk : n < 2 * k
    · have hh : (n : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hk
      constructor <;> linarith
    · have hk' : 2 * k + 1 ≤ n := by omega
      have hh : 2 * (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
      constructor <;> linarith
  by_cases hz : T.singularValues (n - 1) = 0
  · rw [conditionNumber_eq_top_of_smallest_eq_zero _ hz]; exact le_top
  rw [conditionNumber_eq_ratio_of_smallest_ne_zero _ hz]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ ((T.singularValues_pos_iff_ne_zero _).2 hz)).2
  let t := Real.sqrt (((n : ℝ) + 1) / (n - 1))
  have he : t ^ 2 * ((n : ℝ) - 1) = n + 1 := by
    rw [show t ^ 2 = ((n : ℝ) + 1) / (n - 1) from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hn1.ne'
  have hsq : (t * T.singularValues (n - 1)) ^ 2 ≤ T.singularValues 0 ^ 2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg t)).trans (he.le.trans ht)
  exact le_of_sq_le_sq hsq (T.singularValues_nonneg _)

/-- **Upper bound on the decay exponent of optimal sign-matrix conditioning.**
The supremum of admissible exponents for the excess of the minimum condition number of real
sign matrices over one is at most $1$. An exponent $a$ is admissible when that excess equals
$f(n)/n^a$ in every positive order for some nonnegative subpolynomial $f$.

Source: B. Alexeev, J. Jasper and D. G. Mixon, *Asymptotically optimal approximate Hadamard
matrices*, arXiv:2511.14653v2, §3, Theorem 6, pp. 5–6 (https://arxiv.org/pdf/2511.14653v2),
for the lower bound of order $(\log n)/n$ away from multiples of four. The supremum bound
is a consequence; the proof here uses only odd orders. -/
theorem decayExponent_le_one : decayExponent ≤ (1 : EReal) := by
  apply sSup_le
  rintro _ ⟨a, ha, rfl⟩
  change (a : EReal) ≤ ((1 : ℝ) : EReal)
  apply EReal.coe_le_coe_iff.mpr
  by_contra! h
  obtain ⟨f, hf, hκ⟩ := ha
  have hsmall := (hf (a - 1) (sub_pos.mpr h)).bound (show 0 < (1 / 2 : ℝ) by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let n := 2 * N + 3
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp := Real.rpow_pos_of_pos hn0 a
  have hodd := sqrt_ratio_le_minimumConditionNumber_of_odd hn
    (show Odd n from ⟨N + 1, by dsimp [n]; omega⟩)
  have hn1 : (0 : ℝ) < n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hweak : 1 + 1 / (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) / (n - 1)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    field_simp
    nlinarith
  have hl := (ENNReal.ofReal_le_ofReal hweak).trans hodd
  rw [hκ n (by omega)] at hl
  change ENNReal.ofReal _ ≤ 1 + (f n : ENNReal) / ENNReal.ofReal ((n : ℝ) ^ a) at hl
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_div_of_pos hp,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hl
  have hr : 1 + 1 / (n : ℝ) ≤ 1 + (f n : ℝ) / (n : ℝ) ^ a :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hl
  have hb := hN n (by dsimp [n]; omega)
  change ‖(f n : ℝ)‖ ≤ 1 / 2 * ‖(n : ℝ) ^ (a - 1)‖ at hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (f n).coe_nonneg,
    Real.rpow_sub_one hn0.ne', abs_of_pos (div_pos hp hn0)] at hb
  have h₁ : (n : ℝ) ^ a ≤ (f n : ℝ) * n := by
    simpa using (div_le_div_iff₀ hn0 hp).mp
      (show 1 / (n : ℝ) ≤ (f n : ℝ) / (n : ℝ) ^ a by linarith)
  have h₂ : 2 * (f n : ℝ) * n ≤ (n : ℝ) ^ a := by
    rw [show (1 / 2 : ℝ) * ((n : ℝ) ^ a / n) = ((n : ℝ) ^ a / 2) / n by ring] at hb
    linarith [(le_div_iff₀ hn0).mp hb]
  nlinarith

end Matrix.SignConditionNumber
