/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two separated coefficients bound the maximum modulus from below -/

public noncomputable section
namespace Polynomial
open Real Finset Metric
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
namespace TwoCoefficients

private lemma at_angle (p : ℂ[X]) (x : AddCircle (2 * π)) :
    p.toAddCircle x = p.eval (x.toCircle : ℂ) := by simp [toAddCircle, aeval_continuousMap_apply]

private lemma circle_bound (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) : ‖p.eval z‖ ≤ ‖p.toAddCircle‖ := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := 2 * π) Real.two_pi_pos.ne').surjective c
  rw [AddCircle.homeomorphCircle_apply] at hx
  have e : (x.toCircle : ℂ) = z := congrArg (fun v : Circle ↦ (v : ℂ)) hx
  simpa only [at_angle, e] using p.toAddCircle.norm_coe_le_norm x

private lemma phase (a : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖a‖ : ℂ) * u = a := by
  by_cases h : a = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  · have ne := (norm_pos_iff.mpr h).ne'
    exact ⟨a / (‖a‖ : ℂ), by simp [ne], by field_simp [ne]⟩

private lemma align (a b : ℂ) {L M : ℕ} (lm : L < M) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖a * z ^ L + b * z ^ M‖ = ‖a‖ + ‖b‖ := by
  obtain ⟨u, hu, eu⟩ := phase a; obtain ⟨v, hv, ev⟩ := phase b
  obtain ⟨z, root⟩ := IsAlgClosed.exists_pow_nat_eq (u / v) (Nat.sub_pos_of_lt lm)
  have h := congrArg norm root; rw [norm_pow, norm_div, hu, hv, div_one] at h
  have hz : ‖z‖ = 1 := by
    rcases lt_trichotomy ‖z‖ 1 with t | t | t
    · exact False.elim ((pow_lt_one₀ (norm_nonneg _) t (Nat.sub_ne_zero_of_lt lm)).ne h)
    · exact t
    · exact False.elim ((one_lt_pow₀ t (Nat.sub_ne_zero_of_lt lm)).ne' h)
  have vn : v ≠ 0 := by intro zero; simp [zero] at hv
  have e : a * z ^ L + b * z ^ M = ((‖a‖ + ‖b‖ : ℝ) : ℂ) * u * z ^ L := by
    nth_rw 1 [show M = (M - L) + L by omega, pow_add, root]
    push_cast; nth_rw 1 [← eu]; nth_rw 1 [← ev]; field_simp [vn]
  refine ⟨z, hz, ?_⟩; rw [e]
  simp only [norm_mul, norm_pow, hu, hz, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]

-- The positive numbers n+d−L in this range are strictly less than 3d. Only d and 2d survive.
private lemma residue {L M N n : ℕ} (lm : L < M) (mn : M ≤ N) (hn : n ≤ N)
    (gap : max L (N - M) < M - L) : M - L ∣ M - L - L + n ↔ n = L ∨ n = M := by
  let d := M - L
  have low : L < d := (le_max_left _ _).trans_lt gap
  have high : N - M < d := (le_max_right _ _).trans_lt gap
  have eq : M = d + L := by dsimp [d]; omega
  change d ∣ d - L + n ↔ _
  constructor
  · rintro ⟨b, hb⟩; have small : b < 3 := by
      by_contra! big; have h := Nat.mul_le_mul_left d big; omega
    interval_cases b <;> simp_all <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

private lemma isolate (p : ℂ[X]) {L M : ℕ} (lm : L < M) (mn : M ≤ p.natDegree)
    (gap : max L (p.natDegree - M) < M - L) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.coeff L * z ^ L + p.coeff M * z ^ M‖ ≤ ‖p.toAddCircle‖ := by
  let d := M - L
  have dp : 0 < d := Nat.sub_pos_of_lt lm
  let ζ := Complex.exp (2 * π * Complex.I / d)
  have prim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d dp.ne'
  have unit := prim.norm'_eq_one dp.ne'
  let c (n : ℕ) := p.coeff n * z ^ n
  let A (j : ℕ) := (ζ ^ j) ^ (d - L) * p.eval (ζ ^ j * z)
  have one_term (j : ℕ) : A j = ∑ n ∈ range (p.natDegree + 1), c n * (ζ ^ (d - L + n)) ^ j := by
    dsimp only [A]; rw [eval_eq_sum_range, mul_sum]; apply sum_congr rfl; intro n _
    have swap : (ζ ^ (d - L + n)) ^ j = (ζ ^ j) ^ (d - L + n) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [mul_pow, swap, pow_add]; dsimp [c]; ring
  have avg : ∑ j ∈ range d, A j = (d : ℂ) * (c L + c M) := by
    simp_rw [one_term]; rw [sum_comm]
    calc
      _ = ∑ n ∈ range (p.natDegree + 1),
          ((if n = L then (d : ℂ) * c L else 0) + (if n = M then (d : ℂ) * c M else 0)) := by
        apply sum_congr rfl; intro n hn; rw [← mul_sum]
        have iff := (prim.pow_eq_one_iff_dvd (d - L + n)).trans
          (residue lm mn (by simpa using hn) gap)
        by_cases hL : n = L
        · have e := iff.mpr (Or.inl hL); simp only [e, one_pow]
          simp [hL, lm.ne, mul_comm]
        by_cases hM : n = M
        · have e := iff.mpr (Or.inr hM); simp only [e, one_pow]
          simp [hM, lm.ne', mul_comm]
        have ne := mt iff.mp (not_or_intro hL hM)
        have e : (ζ ^ (d - L + n)) ^ d = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, prim.pow_eq_one, one_pow]
        simp [geom_sum_eq ne, e, hL, hM]
      _ = _ := by simp [sum_add_distrib, show L < p.natDegree + 1 by omega,
                         show M < p.natDegree + 1 by omega, mul_add]
  have bound (j : ℕ) : ‖A j‖ ≤ ‖p.toAddCircle‖ := by
    simpa [A, norm_mul, norm_pow, unit] using circle_bound p (z := ζ ^ j * z)
      (by simp [norm_pow, unit, hz])
  have h := (norm_sum_le (range d) A).trans (sum_le_sum (g := fun _ ↦ ‖p.toAddCircle‖)
    fun j _ ↦ bound j)
  rw [avg, norm_mul, Complex.norm_natCast, sum_const, card_range, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast dp : 0 < (d : ℝ))

end TwoCoefficients

open TwoCoefficients in
/-- **Two-coefficient lower bound for the circle maximum.** Let $P$ be a complex polynomial of
degree $N$ with coefficients $a_j$. If $0\le L<M\le N$ and $M-L>\max(L,N-M)$, then
$|a_L|+|a_M|\le\max_{|z|=1}|P(z)|$.

Source: P. Borwein, M. J. Mossinghoff and J. D. Vaaler, *Generalizations of Gonçalves’ inequality*,
Proc. Amer. Math. Soc. 135 (2007), no. 1, 253–261,
[DOI](https://doi.org/10.1090/S0002-9939-06-08454-1), read in
[arXiv:math/0501163v1](https://arxiv.org/pdf/math/0501163v1), §1, Theorem 2, (1.9), p. 3. -/
theorem two_coeff_norm_le_circleMax (p : ℂ[X]) {L M : ℕ} (lm : L < M) (mn : M ≤ p.natDegree)
    (gap : max L (p.natDegree - M) < M - L) : ‖p.coeff L‖ + ‖p.coeff M‖ ≤ ‖p.toAddCircle‖ := by
  obtain ⟨z, hz, e⟩ := align (p.coeff L) (p.coeff M) lm
  rw [← e]; exact isolate p lm mn gap hz

open TwoCoefficients in
/-- **Circle maximum of a binomial.** For complex $a,b$ and integers $0\le L<M$, the maximum
of $|az^L+bz^M|$ on $|z|=1$ is $|a|+|b|$, including when either coefficient vanishes.

Source: P. Borwein, M. J. Mossinghoff and J. D. Vaaler, *Generalizations of Gonçalves’ inequality*,
Proc. Amer. Math. Soc. 135 (2007), no. 1, 253–261,
[DOI](https://doi.org/10.1090/S0002-9939-06-08454-1), read in
[arXiv:math/0501163v1](https://arxiv.org/pdf/math/0501163v1), §3, proof of Theorem 2, (3.1),
p. 7 and the phase alignment immediately following on p. 8. -/
theorem circleMax_binomial (a b : ℂ) {L M : ℕ} (lm : L < M) :
    ‖(monomial L a + monomial M b).toAddCircle‖ = ‖a‖ + ‖b‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
    rw [at_angle, eval_add, eval_monomial, eval_monomial]
    simpa [norm_mul, norm_pow] using norm_add_le (a * (x.toCircle : ℂ) ^ L)
      (b * (x.toCircle : ℂ) ^ M)
  · obtain ⟨z, hz, eq⟩ := align a b lm
    simpa only [eval_add, eval_monomial, eq] using circle_bound (monomial L a + monomial M b) hz

end Polynomial
