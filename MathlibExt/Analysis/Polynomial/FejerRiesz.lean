/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Perfect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar Fejér–Riesz factorization with the zero-free choice of factor -/

public noncomputable section
namespace Polynomial
open Complex Finset Metric
open scoped ComplexConjugate ComplexOrder
namespace FejerRiesz

-- A polynomial that is real and nonnegative on the real axis has conjugate pairs of roots.
-- At a real zero both components of its derivative vanish, so we may remove a pair there too.
private lemma conjugate_eval (H : ℂ[X]) (pos : ∀ x : ℝ, 0 ≤ H.eval (x : ℂ)) (z : ℂ) :
    H.eval (conj z) = conj (H.eval z) := by
  have sym : H.map (starRingEnd ℂ) = H := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (f := Complex.ofReal) Complex.ofReal_injective).mono ?_
    rintro _ ⟨x, rfl⟩; change (H.map _).eval (x : ℂ) = H.eval (x : ℂ)
    simpa only [Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp (pos x)).2]
      using (eval_map_apply (f := starRingEnd ℂ) (p := H) (x : ℂ))
  simpa only [sym] using (eval_map_apply (f := starRingEnd ℂ) (p := H) z)

private lemma double_real (H : ℂ[X]) (pos : ∀ x : ℝ, 0 ≤ H.eval (x : ℂ))
    (r : ℝ) (zero : H.eval (r : ℂ) = 0) : H.derivative.eval (r : ℂ) = 0 := by
  have deriv := (H.hasDerivAt (r : ℂ)).comp_ofReal
  have min : IsLocalMin (fun t : ℝ ↦ (H.eval (t : ℂ)).re) r :=
    Filter.Eventually.of_forall (fun t ↦ by simpa [zero] using (RCLike.nonneg_iff.mp (pos t)).1)
  have re := min.hasDerivAt_eq_zero (reCLM.hasFDerivAt.comp_hasDerivAt r deriv)
  have im := imCLM.hasFDerivAt.comp_hasDerivAt r deriv
  change HasDerivAt (fun t : ℝ ↦ (H.eval (t : ℂ)).im) _ r at im
  have e : (fun t : ℝ ↦ (H.eval (t : ℂ)).im) = fun _ ↦ 0 :=
    _root_.funext fun t ↦ (RCLike.nonneg_iff.mp (pos t)).2
  rw [e] at im
  exact Complex.ext re (im.unique (hasDerivAt_const r 0))

private lemma split_pair (H : ℂ[X]) (pos : ∀ x : ℝ, 0 ≤ H.eval (x : ℂ)) (hd : 0 < H.natDegree) :
    ∃ b : ℂ, b.im ≤ 0 ∧ ∃ G : ℂ[X], H = (X - C b) * (X - C (conj b)) * G := by
  obtain ⟨w, hw⟩ := Complex.exists_root (f := H) (natDegree_pos_iff_degree_pos.mp hd)
  obtain ⟨b, hb, root⟩ : ∃ b : ℂ, b.im ≤ 0 ∧ H.eval b = 0 := by
    by_cases h : w.im ≤ 0
    · exact ⟨w, h, hw.eq_zero⟩
    · exact ⟨conj w, by simp; linarith, by rw [conjugate_eval H pos, hw.eq_zero, map_zero]⟩
  obtain ⟨G, eg⟩ := dvd_iff_isRoot.mpr (show H.IsRoot b from root)
  have cb : G.IsRoot (conj b) := by
    by_cases real : conj b = b
    · have e : (b.re : ℂ) = b := Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp real])
      have h := double_real H pos b.re (e ▸ root)
      rw [e, eg, derivative_mul] at h; simpa [IsRoot, real] using h
    · have h := conjugate_eval H pos b
      rw [root, map_zero, eg, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr real)
  obtain ⟨K, hk⟩ := dvd_iff_isRoot.mpr cb
  exact ⟨b, hb, K, by rw [eg, hk, mul_assoc]⟩

private lemma line_factor (n : ℕ) (H : ℂ[X]) (hd : H.natDegree ≤ 2 * n)
    (pos : ∀ x : ℝ, 0 ≤ H.eval (x : ℂ)) : ∃ Q : ℂ[X], Q.natDegree ≤ n ∧
      (∀ x : ℝ, H.eval (x : ℂ) = (‖Q.eval (x : ℂ)‖ ^ 2 : ℝ)) ∧
      (Q = 0 ∨ ∀ w : ℂ, 0 < w.im → Q.eval w ≠ 0) := by
  classical
  by_cases constant : H.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero constant
    obtain ⟨r, hr, eq⟩ := RCLike.nonneg_iff_exists_ofReal.mp (pos 0)
    have c : H = C (r : ℂ) := by rw [e] at eq ⊢; simp at eq; exact congrArg C eq.symm
    refine ⟨C (Real.sqrt r : ℂ), by simp, fun x ↦ ?_, ?_⟩
    · simp [c, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr]
    · by_cases zero : r = 0
      · left; simp [zero]
      · right; intro w _; simp [Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hr (Ne.symm zero))]
  obtain ⟨b, low, G, eq⟩ := split_pair H pos (Nat.pos_of_ne_zero constant)
  have gn : G ≠ 0 := by rintro rfl; simp_all
  have deg := hd
  rw [eq, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) gn,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C, natDegree_X_sub_C] at deg
  have identity (x : ℝ) : H.eval (x : ℂ) = (‖(x : ℂ) - b‖ ^ 2 : ℝ) * G.eval (x : ℂ) := by
    rw [eq]; simp only [eval_mul, eval_sub, eval_C, eval_X]
    rw [Complex.ofReal_pow, ← Complex.mul_conj']; simp
  have closed : IsClosed {x : ℝ | 0 ≤ G.eval (x : ℂ)} :=
    isClosed_le continuous_const (G.continuous.comp Complex.continuous_ofReal)
  have gp (x : ℝ) : 0 ≤ G.eval (x : ℂ) := by
    apply closed.closure_subset_iff.mpr (show ({b.re}ᶜ : Set ℝ) ⊆ _ from ?_)
      ((dense_compl_singleton b.re) x)
    intro t ht; have ne : (t : ℂ) ≠ b := fun e ↦ ht (by simpa using congrArg Complex.re e)
    change 0 ≤ G.eval (t : ℂ)
    have h := RCLike.nonneg_iff.mp (pos t)
    rw [identity] at h
    have pp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    change 0 ≤ (((‖(t : ℂ) - b‖ ^ 2 : ℝ) : ℂ) * G.eval (t : ℂ)).re ∧
      (((‖(t : ℂ) - b‖ ^ 2 : ℝ) : ℂ) * G.eval (t : ℂ)).im = 0 at h
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at h
    exact RCLike.nonneg_iff.mpr ⟨(mul_nonneg_iff_of_pos_left pp).mp h.1,
      (mul_eq_zero.mp h.2).resolve_left pp.ne'⟩
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨q, hq, qe, free⟩ := line_factor n G (by omega) gp
    refine ⟨(X - C b) * q, natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega), ?_, ?_⟩
    · intro x; rw [identity, qe]; simp [mul_pow]
    · rcases free with h | h
      · left; simp [h]
      · right; intro w hw; simp only [eval_mul, eval_sub, eval_X, eval_C]
        exact mul_ne_zero (sub_ne_zero.mpr (fun e ↦ by rw [e] at hw; linarith)) (h w hw)
termination_by n

-- Homogeneous substitution keeps the degree bound even at the pole of a change of coordinates.
private def form (d : ℕ) (c : Fin (d + 1) → ℂ) (U V : ℂ[X]) : ℂ[X] :=
  ∑ j, C (c j) * U ^ j.val * V ^ (d - j.val)

private lemma form_degree (d : ℕ) (c : Fin (d + 1) → ℂ) {U V : ℂ[X]}
    (hu : U.natDegree ≤ 1) (hv : V.natDegree ≤ 1) : (form d c U V).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le; intro i _
  apply natDegree_mul_le.trans
  have a := (natDegree_C_mul_le (c i) (U ^ i.val)).trans (natDegree_pow_le_of_le i.val hu)
  have b := natDegree_pow_le_of_le (d - i.val) hv
  simp only [mul_one] at a b; omega

private lemma form_eval (d : ℕ) (c : Fin (d + 1) → ℂ) (U V : ℂ[X]) (z : ℂ) (ne : V.eval z ≠ 0) :
    (form d c U V).eval z = V.eval z ^ d * ∑ j, c j * (U.eval z / V.eval z) ^ j.val := by
  rw [form, eval_finsetSum, mul_sum]; apply sum_congr rfl; intro i _
  simp only [eval_mul, eval_C, eval_pow, div_pow]
  have e : V.eval z ^ d = V.eval z ^ (d - i.val) * V.eval z ^ i.val := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [e]; field_simp [ne]

private def T (n : ℕ) (c : Fin (2 * n + 1) → ℂ) (z : ℂ) :=
  ∑ j, c j * z ^ ((j.val : ℤ) - n)

private lemma laurent (n : ℕ) (c : Fin (2 * n + 1) → ℂ) {z : ℂ} (ne : z ≠ 0) :
    T n c z = (∑ j, c j * z ^ j.val) / z ^ n := by
  simp only [T, zpow_sub₀ ne, zpow_natCast, sum_div, mul_div_assoc]

private def toCircle' (x : ℝ) := ((x : ℂ) - I) / (x + I)
private def toLine (z : ℂ) := I * (1 + z) / (1 - z)

private lemma xplus (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro e; have h := congrArg Complex.im e; simp at h

private lemma circle_norm (x : ℝ) : ‖toCircle' x‖ = 1 := by
  have e : (x : ℂ) - I = conj ((x : ℂ) + I) := by simp [sub_eq_add_neg]
  rw [toCircle', norm_div, e, Complex.norm_conj, div_self (norm_pos_iff.mpr (xplus x)).ne']

private lemma line_im (z : ℂ) :
    (toLine z).im = (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
  rw [toLine, Complex.div_im, Complex.sq_norm]; simp only [Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma undo {z : ℂ} (ne : z ≠ 1) {x : ℝ} (ex : toLine z = (x : ℂ)) :
    toCircle' x = z ∧ (1 - z) / (2 * I) * (x + I) = 1 := by
  have h := (div_eq_iff (sub_ne_zero.mpr ne.symm)).mp ex
  constructor
  · apply (div_eq_iff (xplus x)).mpr; linear_combination -h
  · field_simp; linear_combination -h

private def liftLine (n : ℕ) (c : Fin (2 * n + 1) → ℂ) :=
  form (2 * n) c (X - C I) (X + C I)

private lemma lift_eval (n : ℕ) (c : Fin (2 * n + 1) → ℂ) (x : ℝ) :
    (liftLine n c).eval (x : ℂ) = (‖(x : ℂ) + I‖ ^ 2 : ℝ) ^ n * T n c (toCircle' x) := by
  have ne : toCircle' x ≠ 0 := norm_ne_zero_iff.mp (by rw [circle_norm]; exact one_ne_zero)
  have h := form_eval (2 * n) c (X - C I) (X + C I) (x : ℂ) (by simpa using xplus x)
  simp only [eval_add, eval_X, eval_C, eval_sub] at h
  have e : ((x : ℂ) + I) ^ 2 * toCircle' x = (‖(x : ℂ) + I‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']; simp [toCircle', conj_I, pow_two, sub_eq_add_neg]
    field_simp [xplus x]
  rw [liftLine, h, ← e, mul_pow, ← pow_mul, laurent n c ne]
  change _ * (∑ j, c j * toCircle' x ^ j.val) = _
  field_simp [ne]

private def pull (n : ℕ) (G : ℂ[X]) := C ((2 * I)⁻¹ ^ n) *
  form n (fun j ↦ G.coeff j.val) (C I * (1 + X)) (1 - X)

private lemma pull_degree (n : ℕ) (G : ℂ[X]) : (pull n G).natDegree ≤ n := by
  apply (natDegree_C_mul_le ..).trans; apply form_degree
  · exact (natDegree_C_mul_le ..).trans ((natDegree_add_le _ _).trans (by simp))
  · exact (natDegree_sub_le _ _).trans (by simp)

private lemma pull_eval (n : ℕ) (G : ℂ[X]) (deg : G.natDegree ≤ n) {z : ℂ} (ne : z ≠ 1) :
    (pull n G).eval z = ((1 - z) / (2 * I)) ^ n * G.eval (toLine z) := by
  have h := form_eval n (fun j ↦ G.coeff j.val) (C I * (1 + X)) (1 - X) z
    (by simpa using sub_ne_zero.mpr ne.symm)
  simp only [eval_sub, eval_one, eval_X, eval_mul, eval_C, eval_add] at h
  rw [pull, eval_mul, eval_C, h, eval_eq_sum_range' (n := n + 1) (by omega),
    ← Fin.sum_univ_eq_sum_range]
  dsimp only [toLine]; rw [div_pow, div_eq_mul_inv, inv_pow]; ring

end FejerRiesz

open FejerRiesz in
/-- **Scalar Fejér–Riesz factorization.** Let $T(z)=\sum_{k=-n}^n c_kz^k$ be nonnegative on the
unit circle. Then $T(z)=|q(z)|^2$ there for a complex polynomial $q$ of degree at most $n$.
The factor can be chosen with no zeros in the open unit disk unless $T$ vanishes identically on
the circle, in which case $q=0$.

Source: M. A. Dritschel and J. Rovnyak, *The operator Fejér–Riesz theorem*, in *A Glimpse at
Hilbert Space Operators: Paul R. Halmos in Memoriam*, Birkhäuser (2010), 223–254,
[DOI](https://doi.org/10.1007/978-3-0346-0347-8_14), read in
[arXiv:0903.3639v1](https://arxiv.org/pdf/0903.3639v1), §1, p. 2, the unnumbered scalar
Fejér–Riesz theorem. The authors credit Fejér [22] and Riesz [47] (not read). -/
theorem fejer_riesz_outer (n : ℕ) (c : Fin (2 * n + 1) → ℂ) :
    let T (z : ℂ) := ∑ j, c j * z ^ ((j.val : ℤ) - n)
    (∀ z : Circle, 0 ≤ T z) → ∃ q : ℂ[X], q.natDegree ≤ n ∧
      (∀ z : Circle, T z = (‖q.eval (z : ℂ)‖ ^ 2 : ℝ)) ∧
      (q = 0 ∨ ∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0) := by
  intro _ h
  let H := liftLine n c
  have deg : H.natDegree ≤ 2 * n := form_degree _ _ (by simp) (by simp)
  have pos (x : ℝ) : 0 ≤ H.eval (x : ℂ) := by
    rw [show H = _ from rfl, lift_eval]
    exact mul_nonneg (pow_nonneg (by exact_mod_cast sq_nonneg ‖(x : ℂ) + I‖) _)
      (h ⟨toCircle' x, mem_sphere_zero_iff_norm.mpr (circle_norm x)⟩)
  obtain ⟨G, dg, eq, free⟩ := line_factor n H deg pos
  refine ⟨pull n G, pull_degree n G, ?_, ?_⟩
  · change ∀ z : Circle, FejerRiesz.T n c z = _
    have ct : Continuous (fun z : Circle ↦ FejerRiesz.T n c z) := by
      simp_rw [laurent n c (Circle.coe_ne_zero _)]; fun_prop (disch := simp)
    have cq : Continuous (fun z : Circle ↦ ((‖(pull n G).eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
      fun_prop
    have eqOn : Set.EqOn (fun z : Circle ↦ FejerRiesz.T n c z)
        (fun z ↦ ((‖(pull n G).eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ)) {1}ᶜ := by
      intro z hz; have ne : (z : ℂ) ≠ 1 := fun e ↦ hz (Circle.coe_injective e)
      let x := (toLine z).re
      have ex : toLine z = (x : ℂ) := Complex.ext rfl (by simp [line_im _, z.norm_coe])
      obtain ⟨xz, scale⟩ := undo ne ex
      have normScale := congrArg norm scale
      rw [norm_mul, norm_one] at normScale
      have eval := eq x; change (liftLine n c).eval (x : ℂ) = _ at eval
      rw [lift_eval, xz] at eval
      change FejerRiesz.T n c z = ((‖(pull n G).eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ)
      rw [pull_eval n G dg ne, ex, norm_mul, norm_pow, mul_pow, ofReal_mul]
      rw [← eval, ← mul_assoc]
      have r : (‖(1 - (z : ℂ)) / (2 * I)‖ ^ n) ^ 2 * (‖(x : ℂ) + I‖ ^ 2) ^ n = 1 := by
        rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow, ← mul_pow, normScale, one_pow, one_pow]
      have e : (((‖(1 - (z : ℂ)) / (2 * I)‖ ^ n) ^ 2 : ℝ) : ℂ) *
          ((‖(x : ℂ) + I‖ ^ 2 : ℝ) : ℂ) ^ n = 1 := by exact_mod_cast r
      rw [e, one_mul]
    let _ : Nontrivial Circle := ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩
    let _ : Filter.NeBot (nhdsWithin (1 : Circle) ({1}ᶜ : Set Circle)) := by
      simpa [AccPt, nhdsWithin] using PerfectSpace.univ_preperfect (1 : Circle) (Set.mem_univ _)
    exact fun z ↦ congrFun (ct.ext_on (dense_compl_singleton (1 : Circle)) cq eqOn) z
  · rcases free with g | g
    · left; simp [pull, form, g]
    · right; intro z hz; have ne : z ≠ 1 := by rintro rfl; simp at hz
      rw [pull_eval n G dg ne]; apply mul_ne_zero
      · exact pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr ne.symm) (by simp))
      · apply g; rw [line_im _]; exact div_pos (by nlinarith [norm_nonneg z])
          (Complex.normSq_pos.mpr (sub_ne_zero.mpr ne.symm))

end Polynomial
