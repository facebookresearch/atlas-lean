/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRadius
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Sharp numerical radius of a nilpotent contraction

Factor the defect operator and apply the sharp path inequality to the norms of the defect
coordinates. The sine recurrence proves the path inequality and supplies a maximizing vector
for the truncated adjoint shift.
-/

open Finset Real
open scoped InnerProductSpace
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock)

namespace MathlibExt.Analysis.InnerProductSpace.NumericalRadius
namespace Nilpotent

private noncomputable def theta (n : ℕ) := π / ((n : ℝ) + 1)

private noncomputable def s (n k : ℕ) := sin ((k : ℝ) * theta n)

private lemma s_end (n : ℕ) : s n (n + 1) = 0 := by
  simp only [s, theta, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℝ) + 1) * (π / ((n : ℝ) + 1)) = π by field_simp]; exact sin_pi

private lemma s_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : 0 < s n k := by
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by exact_mod_cast hk) (div_pos pi_pos (by positivity))
  · change (k : ℝ) * (π / ((n : ℝ) + 1)) < π
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have h : (k : ℝ) < n + 1 := by exact_mod_cast (show k < n + 1 by omega)
    nlinarith [mul_pos (sub_pos.mpr h) pi_pos]

private lemma s_rec (n k : ℕ) : s n k + s n (k + 2) = 2 * cos (theta n) * s n (k + 1) := by
  let t := theta n
  change sin ((k : ℝ) * t) + sin (((k + 2 : ℕ) : ℝ) * t) = 2 * cos t * sin (((k + 1 : ℕ) : ℝ) * t)
  push_cast
  rw [show (k : ℝ) * t = (k + 1) * t - t by ring,
    show ((k : ℝ) + 2) * t = (k + 1) * t + t by ring, sin_sub, sin_add]
  ring

-- Weight the edge between k and k+1 by consecutive entries of the positive sine vector.
-- The difference of the square terms telescopes, leaving the path Rayleigh bound.
private lemma path_bound (n : ℕ) (a : ℕ → ℝ) (ha : a n = 0) :
    ∑ k ∈ range n, a k * a (k + 1) ≤ cos (theta n) * ∑ k ∈ range n, a k ^ 2 := by
  let b (k : ℕ) := s n k / s n (k + 1)
  let f (k : ℕ) := b k * a k ^ 2
  have edge (k : ℕ) (hk : k < n) : 2 * (a k * a (k + 1)) ≤
      2 * cos (theta n) * a k ^ 2 + (f (k + 1) - f k) := by
    have hx := s_pos (Nat.succ_pos k) (show k + 1 ≤ n by omega)
    have hrec := s_rec n k
    dsimp only [f, b]; by_cases h : k + 1 = n
    · have hy : s n (k + 2) = 0 := h ▸ s_end _
      simp only [show a (k + 1) = 0 from h ▸ ha, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_sub]
      rw [hy, add_zero] at hrec; rw [hrec, mul_div_cancel_right₀ _ hx.ne']; linarith
    · have hy := s_pos (by omega : 0 < k + 2) (show k + 2 ≤ n by omega)
      rw [show s n k = 2 * cos (theta n) * s n (k + 1) - s n (k + 2) by linarith]
      change _ ≤ _ + (s n (k + 1) / s n (k + 2) * _ - _)
      field_simp [hx.ne', hy.ne']
      nlinarith [sq_nonneg (s n (k + 2) * a k - s n (k + 1) * a (k + 1))]
  have he := sum_le_sum (s := range n) (fun k hk => edge k (mem_range.mp hk))
  rw [sum_add_distrib, sum_range_sub, ← mul_sum, ← mul_sum] at he
  have hf : f n = 0 := by simp [f, ha]
  have h0 : f 0 = 0 := by simp [f, b, s]
  rw [hf, h0, sub_zero, add_zero] at he
  linarith

private lemma defect {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hc : ‖T‖ ≤ 1) : ∃ D : H →L[ℂ] H, ∀ x y,
    ⟪D x, D y⟫_ℂ = ⟪x, y⟫_ℂ - ⟪T x, T y⟫_ℂ := by
  have h : 0 ≤ 1 - star T * T := sub_nonneg.mpr <| T.norm_map_le_norm_iff_le.mp fun x =>
    (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  refine ⟨D, fun x y => ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right D, show D.adjoint (D y) = (star D * D) y from rfl,
    ← hD, sub_apply, one_apply_eq_self, inner_sub_right]
  rw [show (star T * T) y = T.adjoint (T y) from rfl, ContinuousLinearMap.adjoint_inner_right]

private lemma cos_pos {n : ℕ} (hn : 2 ≤ n) : 0 < cos (theta n) := by
  apply Real.cos_pos_of_mem_Ioo
  have hp : 0 < theta n := div_pos pi_pos (by positivity)
  refine ⟨by linarith [pi_pos], ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_pos (show 0 < (n : ℝ) - 1 by linarith) pi_pos]

-- The defect coordinates have total squared norm one. Their adjacent inner products
-- telescope to the original numerical value because the last power of T is zero.
private lemma upper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {n : ℕ} (hn : 2 ≤ n) (hnil : T ^ n = 0) (hc : ‖T‖ ≤ 1) :
    numericalRadius T ≤ cos (theta n) := by
  obtain ⟨D, hD⟩ := defect T hc
  apply numericalRadius_le (cos_pos hn).le
  intro x hx
  let v (k : ℕ) := (T ^ k) x
  have step (k : ℕ) : T (v k) = v (k + 1) := by simp only [v, pow_succ', mul_apply_eq_comp]
  have vn : v n = 0 := by simp [v, hnil]
  have ips : ∑ k ∈ range n, ⟪D (v (k + 1)), D (v k)⟫_ℂ = ⟪T x, x⟫_ℂ := by
    simp_rw [hD, step]; rw [sum_range_sub' (fun k => ⟪v (k + 1), v k⟫_ℂ)]; simp [vn, v]
  have ens : ∑ k ∈ range n, ‖D (v k)‖ ^ 2 = 1 := by
    have en (k : ℕ) : ‖D (v k)‖ ^ 2 = ‖v k‖ ^ 2 - ‖v (k + 1)‖ ^ 2 := by
      have h := congrArg Complex.re (hD (v k) (v k))
      simpa [step, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h
    simp_rw [en]; rw [sum_range_sub' (fun k => ‖v k‖ ^ 2)]; simp [vn, v, hx]
  calc ‖⟪T x, x⟫_ℂ‖ = ‖∑ k ∈ range n, ⟪D (v (k + 1)), D (v k)⟫_ℂ‖ := congrArg norm ips.symm
       _ ≤ ∑ k ∈ range n, ‖⟪D (v (k + 1)), D (v k)⟫_ℂ‖ := norm_sum_le _ _
       _ ≤ ∑ k ∈ range n, ‖D (v k)‖ * ‖D (v (k + 1))‖ := sum_le_sum fun k _ =>
         (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
       _ ≤ _ := (path_bound n (fun k => ‖D (v k)‖) (by simp [vn])).trans_eq (by rw [ens, mul_one])

open Matrix MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

private abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable abbrev shift (n : ℕ) : E n →L[ℂ] E n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (jordanBlock n (0 : ℂ))

private def ext0 {n : ℕ} (x : E n) (k : ℕ) : ℂ := if h : k < n then x ⟨k, h⟩ else 0

private lemma shifted {n : ℕ} (x : E n) (k : ℕ) : ext0 (shift n x) k = ext0 x (k + 1) := by
  classical
  by_cases hk : k < n
  · rw [ext0, dite_eq_left hk]; change ((jordanBlock n (0 : ℂ)) *ᵥ x.ofLp) ⟨k, hk⟩ = _
    by_cases hj : k + 1 < n
    · rw [ext0, dite_eq_left hj]; let j : Fin n := ⟨k + 1, hj⟩
      change ∑ i, jordanBlock n (0 : ℂ) ⟨k, hk⟩ i * x i = x j
      rw [Fintype.sum_eq_single j]
      · simp [jordanBlock, j]
      · intro i hi; simp [jordanBlock, show k + 1 ≠ i.val from fun h => hi (Fin.ext h.symm)]
    · have hne (i : Fin n) : k + 1 ≠ i.val := fun h => hj (h ▸ i.isLt)
      simp [Matrix.mulVec, dotProduct, jordanBlock, ext0, hj, hne]
  · simp [ext0, hk, show ¬ k + 1 < n by omega]

private lemma power_zero (n : ℕ) : shift n ^ n = 0 := by
  have hp (k : ℕ) (x : E n) (i : ℕ) : ext0 ((shift n ^ k) x) i = ext0 x (i + k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      rw [shifted, ih, show i + 1 + k = i + (k + 1) by omega]
  ext x i; have h := hp n x i.val; simpa [ext0, i.isLt, show ¬ i.val + n < n by omega] using h

private lemma sum_norm (n : ℕ) (x : E n) : ∑ k ∈ range n, ‖ext0 x k‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ‖ext0 x k‖ ^ 2), EuclideanSpace.norm_sq_eq]
  simp [ext0]

private lemma shift_contraction (n : ℕ) : ‖shift n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sum_norm, ← sum_norm]; simp_rw [shifted]
  have h := sum_range_sub (fun k => ‖ext0 x k‖ ^ 2) n
  rw [sum_sub_distrib] at h
  simp only [ext0, dite_eq_right (lt_irrefl n), norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_sub] at h
  dsimp only [ext0]; linarith [sq_nonneg ‖if h : 0 < n then x ⟨0, h⟩ else 0‖]

-- The sine vector attains equality in the scalar path bound.
private lemma sine_quadratic (n : ℕ) : ∑ k ∈ range n, s n (k + 2) * s n (k + 1) =
    cos (theta n) * ∑ k ∈ range n, s n (k + 1) ^ 2 := by
  let f k := s n k * s n (k + 1)
  have h (k : ℕ) : 2 * (s n (k + 2) * s n (k + 1)) =
      2 * cos (theta n) * s n (k + 1) ^ 2 + (f (k + 1) - f k) := by
    dsimp [f]; linear_combination (s n (k + 1)) * (s_rec n k)
  have hh := sum_congr (s₁ := range n) rfl fun k _ => h k
  rw [sum_add_distrib, sum_range_sub, ← mul_sum, ← mul_sum] at hh
  have hf : f n = 0 := by simp [f, s_end]
  have h0 : f 0 = 0 := by simp [f, s]
  rw [hf, h0, sub_zero, add_zero] at hh; linarith

private lemma shift_exact (n : ℕ) (hn : 2 ≤ n) : numericalRadius (shift n) = cos (theta n) := by
  apply le_antisymm (upper _ hn (power_zero n) (shift_contraction n))
  let x : E n := WithLp.toLp 2 (fun i : Fin n => (s n (i.val + 1) : ℂ))
  have xnz : x ≠ 0 := by
    intro he; let i : Fin n := ⟨0, by omega⟩; have h := congrArg (fun y : E n => y i) he
    have hp := s_pos (n := n) (k := 1) (by decide) (by omega)
    have h0 : (s n 1 : ℂ) = 0 := h; exact hp.ne' (by exact_mod_cast h0)
  have ex (k : ℕ) (hk : k ≤ n) : ext0 x k = (s n (k + 1) : ℂ) := by
    rcases lt_or_eq_of_le hk with h | rfl
    · simp [ext0, h, x]
    · simp [ext0, s_end]
  have hquad : inner ℂ (shift n x) x = ∑ k ∈ range n, ((s n (k + 2) * s n (k + 1) : ℝ) : ℂ) := by
    rw [← Fin.sum_univ_eq_sum_range]; change ∑ i : Fin n, x i * star ((shift n x) i) = _
    apply sum_congr rfl; intro i _
    have hh : (shift n x) i = (s n (i.val + 2) : ℂ) := by
      have e := shifted x i.val
      rw [ex _ (by omega : i.val + 1 ≤ n)] at e; simpa [ext0, i.isLt] using e
    change x i * star ((shift n x) i) = _
    rw [hh]; simp [x, mul_comm]
  have hnrm : ‖x‖ ^ 2 = ∑ k ∈ range n, s n (k + 1) ^ 2 := by
    rw [← sum_norm]; apply sum_congr rfl; intro k hk
    rw [ex k (mem_range.mp hk).le, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have he : inner ℂ (shift n x) x = ((cos (theta n) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hquad, hnrm, ← sine_quadratic, Complex.ofReal_sum]
  have hh := abs_re_quadForm_div_le_numericalRadius (shift n) x
  rw [he] at hh
  change |(↑(cos (theta n) * ‖x‖ ^ 2) : ℂ).re| / ‖x‖ ^ 2 ≤ _ at hh
  rwa [Complex.ofReal_re, abs_of_nonneg (mul_nonneg (cos_pos hn).le (sq_nonneg _)),
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr xnz))] at hh

end Nilpotent

/-- **Haagerup–de la Harpe bound for nilpotent contractions.** Let $T$ be a contraction on a
finite-dimensional complex Hilbert space. If $T^n=0$ for an integer $n\ge 2$, then its numerical
radius, the supremum of $|\langle Tx,x\rangle|$ over unit vectors, is at most
$\cos(\pi/(n+1))$. The exponent need not be the least one for which the power vanishes.

Source: stated in H. Gaaya, *On the numerical radius of the truncated adjoint shift*, Extracta
Mathematicae 25 (2010), no. 2, 165–182, read in arXiv:1202.3963v1, abstract and §1, Theorem 1.1,
p. 2 (https://arxiv.org/pdf/1202.3963v1#page=2), attributing the bound to Haagerup and de la
Harpe. The zero-space convention is included here. -/
public theorem numericalRadius_le_cos_of_pow_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) {n : ℕ} (hn : 2 ≤ n)
    (hT : T ^ n = 0) (hc : ‖T‖ ≤ 1) : numericalRadius T ≤ cos (π / ((n : ℝ) + 1)) := by
  let _ := FiniteDimensional.completeSpace ℂ H
  exact Nilpotent.upper T hn hT hc

/-- **The truncated shift attains the nilpotent numerical-radius bound.** For $n\ge 2$, let $S$
be the $n\times n$ matrix with ones on the first superdiagonal and zeros elsewhere, acting on
complex Euclidean space. Then $S^n=0$, $S$ is a contraction, and its numerical radius is
$\cos(\pi/(n+1))$.

Source: stated in H. Gaaya, *On the numerical radius of the truncated adjoint shift*, Extracta
Mathematicae 25 (2010), no. 2, 165–182, read in arXiv:1202.3963v1, abstract and §1, p. 2,
(1.1) and Theorem 1.1 (https://arxiv.org/pdf/1202.3963v1#page=2), attributing sharpness to
Haagerup and de la Harpe. The superdiagonal convention is the adjoint of the displayed shift. -/
public theorem numericalRadius_jordanBlock_zero (n : ℕ) (hn : 2 ≤ n) :
    let S := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (jordanBlock n (0 : ℂ))
    S ^ n = 0 ∧ ‖S‖ ≤ 1 ∧ numericalRadius S = cos (π / ((n : ℝ) + 1)) :=
  ⟨Nilpotent.power_zero n, Nilpotent.shift_contraction n, Nilpotent.shift_exact n hn⟩

end MathlibExt.Analysis.InnerProductSpace.NumericalRadius
