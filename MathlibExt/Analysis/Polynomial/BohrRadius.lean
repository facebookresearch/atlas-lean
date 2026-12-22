/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bohr's radius for complex polynomials -/

public noncomputable section
namespace Polynomial
open Real Metric Finset
open scoped ComplexConjugate
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
namespace Bohr

private lemma at_angle (p : ℂ[X]) (x : AddCircle (2 * π)) :
    p.toAddCircle x = p.eval (x.toCircle : ℂ) := by simp [toAddCircle, aeval_continuousMap_apply]

private lemma disk (p : ℂ[X]) {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖p.eval u‖ ≤ ‖p.toAddCircle‖ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    p.differentiable.diffContOnCl
  · intro v hv; have unit : ‖v‖ = 1 := by simpa [frontier_ball _ one_ne_zero] using hv
    let c : Circle := ⟨v, mem_sphere_zero_iff_norm.mpr unit⟩
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := 2 * π) Real.two_pi_pos.ne').surjective c
    rw [AddCircle.homeomorphCircle_apply] at hx
    have e : (x.toCircle : ℂ) = v := congrArg (fun z : Circle ↦ (z : ℂ)) hx
    simpa only [at_angle, e] using p.toAddCircle.norm_coe_le_norm x
  · simpa [closure_ball _ one_ne_zero] using hu

-- Rotational averaging keeps precisely the coefficients whose indices are multiples of k.
private lemma contract_bound (p : ℂ[X]) {k : ℕ} (hk : 0 < k) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(contract k p).eval w‖ ≤ ‖p.toAddCircle‖ := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w hk
  have hz : ‖z‖ ≤ 1 := by rw [norm_pow] at hw; by_contra! h; exact hw.not_gt (one_lt_pow₀ h hk.ne')
  let ζ := Complex.exp (2 * π * Complex.I / k)
  have prim : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  let q := expand ℂ k (contract k p)
  let n := max p.natDegree q.natDegree + 1
  have avg : (k : ℂ) * q.eval z = ∑ j ∈ range k, p.eval (ζ ^ j * z) := by
    rw [eval_eq_sum_range' (n := n) (by dsimp [n]; omega), mul_sum]
    simp_rw [eval_eq_sum_range' (p := p) (n := n) (by dsimp [n]; omega)]
    rw [sum_comm]; apply sum_congr rfl; intro i _
    have powers (j : ℕ) : (ζ ^ j * z) ^ i = (ζ ^ i) ^ j * z ^ i := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    simp_rw [powers, show ∀ j : ℕ, p.coeff i * ((ζ ^ i) ^ j * z ^ i) =
        (p.coeff i * z ^ i) * (ζ ^ i) ^ j from fun _ ↦ by ring]
    rw [← mul_sum]; dsimp [q]; rw [coeff_expand hk, coeff_contract hk.ne']
    by_cases hi : k ∣ i
    · simp [hi, Nat.div_mul_cancel hi, (prim.pow_eq_one_iff_dvd i).mpr hi]; ring
    · have ne := mt (prim.pow_eq_one_iff_dvd i).mp hi
      have e : (ζ ^ i) ^ k = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, prim.pow_eq_one, one_pow]
      simp [hi, geom_sum_eq ne, e]
  have unit : ‖ζ‖ = 1 := prim.norm'_eq_one hk.ne'
  have term (j : ℕ) : ‖p.eval (ζ ^ j * z)‖ ≤ ‖p.toAddCircle‖ :=
    disk p (by simpa [norm_mul, norm_pow, unit] using hz)
  have bound := (norm_sum_le (range k) (fun j ↦ p.eval (ζ ^ j * z))).trans
    (sum_le_sum (g := fun _ ↦ ‖p.toAddCircle‖) fun j _ ↦ term j)
  rw [← avg, norm_mul, Complex.norm_natCast, sum_const, card_range, nsmul_eq_mul] at bound
  simpa only [q, expand_eval] using
    le_of_mul_le_mul_left bound (by exact_mod_cast hk : 0 < (k : ℝ))

private lemma automorphism_gap (c w : ℂ) :
    ‖1 - conj c * w‖ ^ 2 - ‖w - c‖ ^ 2 = (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im]; ring

-- Schwarz's lemma applied to a disk automorphism bounds the first coefficient of the contraction.
private lemma first (q : ℂ[X]) (small : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖q.eval w‖ < 1) :
    ‖q.coeff 1‖ ≤ 1 - ‖q.coeff 0‖ ^ 2 := by
  let c := q.eval 0
  have hc : ‖c‖ < 1 := small 0 (by simp)
  let g (z : ℂ) := (q.eval z - c) / (1 - conj c * q.eval z)
  have den (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - conj c * q.eval z ≠ 0 := by
    apply sub_ne_zero.mpr; intro eq
    have lt : ‖conj c * q.eval z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc.le).trans_lt (small z hz)
    simp only [← eq, norm_one, lt_self_iff_false] at lt
  have hol : DifferentiableOn ℂ g (ball 0 1) := by
    apply (q.differentiable.differentiableOn.sub_const c).div
      ((q.differentiable.differentiableOn.const_mul _).const_sub _)
    intro z hz; exact den z (by simpa using (show ‖z‖ < 1 by simpa using hz).le)
  have pt : g 0 = 0 := by simp [g, c]
  have bound := Complex.norm_deriv_le_one_of_mapsTo_ball hol (fun z hz ↦ by
    rw [pt]; change dist (g z) 0 ≤ 1; rw [dist_zero_right]; dsimp only [g]; rw [norm_div]
    have hz' : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa using hz).le
    rw [div_le_one (norm_pos_iff.mpr (den z hz'))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := automorphism_gap c (q.eval z)
    nlinarith [mul_nonneg (show 0 ≤ 1 - ‖c‖ ^ 2 by nlinarith [norm_nonneg c])
      (show 0 ≤ 1 - ‖q.eval z‖ ^ 2 by nlinarith [small z hz', norm_nonneg (q.eval z)])])
    (by norm_num : (0 : ℝ) < 1)
  have h := ((q.hasDerivAt 0).sub_const c).div
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((q.hasDerivAt 0).const_mul (conj c)))
    (den 0 (by simp))
  have d0 : q.derivative.eval 0 = q.coeff 1 := by simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  have dz : deriv g 0 = q.coeff 1 / (1 - conj c * c) := by
    change HasDerivAt g _ 0 at h
    rw [h.deriv, d0]
    change (_ * (1 - conj c * c) - (c - c) * _) / (1 - conj c * c) ^ 2 = _
    have ne : 1 - conj c * c ≠ 0 := den 0 (by simp)
    field_simp [ne]; ring
  have normden : ‖1 - conj c * c‖ = 1 - ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.sq_norm,
      abs_of_nonneg (by nlinarith [norm_nonneg c])]
  rw [dz, norm_div, div_le_one (norm_pos_iff.mpr (den 0 (by simp))), normden] at bound
  simpa only [c, coeff_zero_eq_eval_zero] using bound

private lemma normalized (p : ℂ[X]) {s : ℝ} (hs : ‖p.toAddCircle‖ < s) {k : ℕ} (hk : 0 < k) :
    ‖p.coeff k‖ / s ≤ 1 - (‖p.coeff 0‖ / s) ^ 2 := by
  have sp := (norm_nonneg _).trans_lt hs
  let q := C (s : ℂ)⁻¹ * contract k p
  have h := first q (fun w hw ↦ by
    simp only [q, eval_mul, eval_C, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos sp]; rw [inv_mul_eq_div, div_lt_one sp]
    exact (contract_bound p hk hw).trans_lt hs)
  simpa [q, coeff_C_mul, coeff_contract hk.ne', norm_mul, abs_of_pos sp, div_eq_inv_mul] using h

end Bohr

open Bohr in
/-- **Bohr's inequality for polynomials.** For $0\le r\le 1/3$, the sum $\sum_k|a_k|r^k$ for a
complex polynomial $p(z)=\sum_k a_k z^k$ is at most its maximum modulus on the unit circle.

Source: Y. Abu Muhanna, R. M. Ali and S. Ponnusamy, *On the Bohr inequality*, in *Progress in
Approximation Theory and Applicable Complex Analysis: In Memory of Q. I. Rahman*, Springer
Optimization and Its Applications 117 (2017), 269–300,
[DOI](https://doi.org/10.1007/978-3-319-49242-1_13), read in
[arXiv:1612.00597v1](https://arxiv.org/pdf/1612.00597v1), §2, Theorem A, (1), p. 3, specialized
to polynomials. The authors credit Bohr with radius $1/6$ and M. Riesz, I. Schur and N. Wiener
independently with the sharp radius $1/3$. -/
theorem bohr_polynomial (p : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) (small : r ≤ 1 / 3) :
    (∑ j ∈ range (p.natDegree + 1), ‖p.coeff j‖ * r ^ j) ≤ ‖p.toAddCircle‖ := by
  apply le_of_forall_gt_imp_ge_of_dense; intro s hs
  have sp := (norm_nonneg _).trans_lt hs
  let c := ‖p.coeff 0‖
  have cs : c < s := by simpa only [c, coeff_zero_eq_eval_zero] using
    (disk p (u := 0) (by simp)).trans_lt hs
  have hk (j : ℕ) : ‖p.coeff (j + 1)‖ ≤ 2 * (s - c) := by
    have h := normalized p hs (Nat.succ_pos j)
    change _ / s ≤ 1 - (c / s) ^ 2 at h
    field_simp [sp] at h; nlinarith [sq_nonneg (s - c)]
  have geom : (∑ j ∈ range p.natDegree, r ^ (j + 1)) ≤ 1 / 2 := by
    have h := geom_sum_mul (x := r) p.natDegree
    simp_rw [pow_succ]; rw [← sum_mul]
    have hle : (∑ j ∈ range p.natDegree, r ^ j) * (1 - r) ≤ 1 := by
      nlinarith [pow_nonneg hr p.natDegree]
    nlinarith [mul_nonneg (sum_nonneg (s := range p.natDegree) fun i _ ↦ pow_nonneg hr i)
      (show 0 ≤ 1 - 3 * r by linarith)]
  rw [sum_range_succ']; simp only [pow_zero, mul_one]
  have h := sum_le_sum (s := range p.natDegree) (fun j _ ↦
    mul_le_mul_of_nonneg_right (hk j) (pow_nonneg hr (j + 1)))
  rw [← mul_sum] at h; change _ + c ≤ s
  linarith [mul_le_mul_of_nonneg_left geom (by linarith : 0 ≤ 2 * (s - c))]

namespace Bohr

-- Changing the sign of every nonconstant coefficient is bounded by the coefficient majorant.
private lemma reverse_signs (p : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    2 * (p.eval 0).re - (p.eval (r : ℂ)).re ≤
      ∑ j ∈ range (p.natDegree + 1), ‖p.coeff j‖ * r ^ j := by
  rw [← coeff_zero_eq_eval_zero, eval_eq_sum_range, sum_range_succ', sum_range_succ']
  simp only [pow_zero, mul_one, Complex.add_re, Complex.re_sum, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h := sum_le_sum (s := range p.natDegree) (fun j _ ↦
    mul_le_mul_of_nonneg_right (show -(p.coeff (j + 1)).re ≤ ‖p.coeff (j + 1)‖ by
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (pow_nonneg hr (j + 1)))
  simp only [neg_mul, sum_neg_distrib] at h; linarith [Complex.re_le_norm (p.coeff 0)]

private def truncation (a : ℝ) (N : ℕ) : ℂ[X] :=
  C (a : ℂ) - C ((1 - a ^ 2 : ℝ) : ℂ) * X * ∑ j ∈ range N, (C (a : ℂ) * X) ^ j

private def mobius (a : ℝ) (z : ℂ) := ((a : ℂ) - z) / (1 - (a : ℂ) * z)

private lemma denominator {a : ℝ} (ap : 0 < a) (ha : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - a ≤ ‖1 - (a : ℂ) * z‖ ∧ 1 - (a : ℂ) * z ≠ 0 := by
  have h := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * z)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ap] at h
  have le : 1 - a ≤ ‖1 - (a : ℂ) * z‖ := by nlinarith [mul_le_mul_of_nonneg_left hz ap.le]
  exact ⟨le, norm_pos_iff.mp ((sub_pos.mpr ha).trans_le le)⟩

private lemma uniform_error {a : ℝ} (ap : 0 < a) (ha : a < 1) (N : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(truncation a N).eval z - mobius a z‖ ≤ (1 + a) * a ^ N := by
  obtain ⟨lower, ne⟩ := denominator ap ha hz
  have e : (truncation a N).eval z - mobius a z =
      (((1 - a ^ 2 : ℝ) : ℂ) * z * ((a : ℂ) * z) ^ N) / (1 - (a : ℂ) * z) := by
    simp only [truncation, eval_sub, eval_mul, eval_C, eval_X, eval_finsetSum, eval_pow, mobius]
    push_cast; field_simp [ne]
    linear_combination (1 - (a : ℂ) ^ 2) * z * geom_sum_mul ((a : ℂ) * z) N
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne)]
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ap, abs_of_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2)]
  calc
    _ ≤ (1 - a ^ 2) * 1 * (a * 1) ^ N := by gcongr <;> nlinarith
    _ = (1 + a) * a ^ N * (1 - a) := by ring
    _ ≤ _ := by gcongr

private lemma trunc_norm {a : ℝ} (ap : 0 < a) (ha : a < 1) (N : ℕ) :
    ‖(truncation a N).toAddCircle‖ ≤ 1 + (1 + a) * a ^ N := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x; rw [at_angle]
  let z : ℂ := x.toCircle
  have unit : ‖z‖ = 1 := Circle.norm_coe _
  have bound : ‖mobius a z‖ = 1 := by
    have h := automorphism_gap (a : ℂ) z
    rw [unit, one_pow, sub_self, mul_zero, sub_eq_zero] at h
    rw [mobius, norm_div, norm_sub_rev (a : ℂ) z]
    have eq := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    simp only [Complex.conj_ofReal] at eq
    rw [eq, div_self (by rw [← eq]; exact (norm_pos_iff.mpr (denominator ap ha unit.le).2).ne')]
  have err := uniform_error ap ha N unit.le
  have tri := norm_add_le ((truncation a N).eval z - mobius a z) (mobius a z)
  rw [sub_add_cancel, bound] at tri; linarith

end Bohr

open Bohr in
/-- **Sharpness of the polynomial Bohr radius.** For each $1/3<r<1$ there is a complex polynomial
whose coefficient majorant at $r$ exceeds its own maximum modulus on the unit circle.

Source: Y. Abu Muhanna, R. M. Ali and S. Ponnusamy, *On the Bohr inequality*, in *Progress in
Approximation Theory and Applicable Complex Analysis: In Memory of Q. I. Rahman*, Springer
Optimization and Its Applications 117 (2017), 269–300,
[DOI](https://doi.org/10.1007/978-3-319-49242-1_13), read in
[arXiv:1612.00597v1](https://arxiv.org/pdf/1612.00597v1), §2, Theorem A and discussion, pp. 3–4,
for analytic sharpness; §2.1, p. 4, for the disk automorphism. On p. 23 the authors recall
Guadarrama’s bounds [47] (not read) on the degree-bounded polynomial radii, which imply their
limit is $1/3$. -/
theorem bohr_polynomial_sharp {r : ℝ} (lo : 1 / 3 < r) (hi : r < 1) : ∃ p : ℂ[X],
    ‖p.toAddCircle‖ < ∑ j ∈ range (p.natDegree + 1), ‖p.coeff j‖ * r ^ j := by
  have rp : 0 < r := by linarith
  obtain ⟨a, al, ah⟩ := exists_between (show (1 - r) / (2 * r) < 1 by
    rw [div_lt_one (by positivity)]; linarith)
  have ap := (div_pos (sub_pos.mpr hi) (mul_pos zero_lt_two rp)).trans al
  have den : 0 < 1 - a * r := by nlinarith [mul_lt_mul_of_pos_left hi ap]
  let F := (a - r) / (1 - a * r)
  have gap : 0 < 2 * a - F - 1 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp al
    dsimp [F]; field_simp [den]; nlinarith [mul_pos (sub_pos.mpr ah)
      (show 0 < 2 * a * r + r - 1 by linarith)]
  obtain ⟨N, tail⟩ := exists_pow_lt_of_lt_one (div_pos gap (by positivity : 0 < 2 * (1 + a))) ah
  have t := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + a))).mp tail
  let p := truncation a N
  have zero : p.eval 0 = (a : ℂ) := by simp [p, truncation]
  have small := uniform_error ap ah N (z := (r : ℂ)) (by simpa [abs_of_pos rp] using hi.le)
  have fval : mobius a (r : ℂ) = (F : ℂ) := by simp [mobius, F]
  rw [fval] at small
  have re := Complex.re_le_norm (p.eval (r : ℂ) - (F : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at re
  have bound := trunc_norm ap ah N
  have lower := reverse_signs p rp.le; rw [zero, Complex.ofReal_re] at lower
  refine ⟨p, ?_⟩; change ‖p.eval (r : ℂ) - (F : ℂ)‖ ≤ _ at small
  change ‖p.toAddCircle‖ ≤ _ at bound; linarith

end Polynomial
