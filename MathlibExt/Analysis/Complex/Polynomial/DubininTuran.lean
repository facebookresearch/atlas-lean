/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dubinin's refinement of Turán's polynomial inequality -/

public noncomputable section
namespace Polynomial
namespace DubininTuran

private def deficit (a : ℝ) : ℝ := (1 - a) / (1 + a)

-- Products of root moduli recover the constant coefficient, whereas the logarithmic
-- derivative is a sum. This inequality links the two without dividing by a root modulus.
private lemma deficit_mul {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    deficit (a * b) ≤ deficit a + deficit b := by
  have ab : a * b ≤ 1 := (mul_le_mul_of_nonneg_right a1 b0).trans (by simpa using b1)
  have id : deficit a + deficit b - deficit (a * b) =
      (1 - a) * (1 - b) * (1 - a * b) / ((1 + a) * (1 + b) * (1 + a * b)) := by
    unfold deficit; field_simp; ring
  apply sub_nonneg.mp; rw [id]
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1))
    (sub_nonneg.mpr ab)) (by positivity)

private lemma single_root {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) (hne : z ≠ w) :
    1 + deficit ‖w‖ ≤ 2 * (z / (z - w)).re := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  let u := w / z
  have un : ‖u‖ = ‖w‖ := by simp [u, hz]
  have den : 1 - u ≠ 0 := by
    intro h; apply hne
    have e := (div_eq_iff nz).mp (sub_eq_zero.mp h).symm
    simpa using e.symm
  have rot : z / (z - w) = 1 / (1 - u) := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hne) den).mpr; dsimp [u]; field_simp
  have id : Complex.normSq (1 - u) = 1 - 2 * u.re + ‖u‖ ^ 2 := by
    rw [Complex.sq_norm]; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]; ring
  have low : 1 / (1 + ‖u‖) ≤ (1 / (1 - u)).re := by
    rw [one_div (1 - u), Complex.inv_re, Complex.sub_re, Complex.one_re,
      div_le_div_iff₀ (by positivity) (Complex.normSq_pos.mpr den), id]
    have h₁ : 0 ≤ 1 - ‖u‖ := sub_nonneg.mpr (un.trans_le hw)
    have h₂ := (abs_le.mp (Complex.abs_re_le_norm u)).1
    nlinarith [mul_nonneg h₁ (show 0 ≤ ‖u‖ + u.re by linarith)]
  rw [rot, ← un]; calc
    1 + deficit ‖u‖ = 2 * (1 / (1 + ‖u‖)) := by unfold deficit; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by norm_num)

private lemma prod_le (s : Multiset ℂ) (h : ∀ w ∈ s, ‖w‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    rw [Multiset.prod_cons, norm_mul]
    calc ‖w‖ * ‖s.prod‖ ≤ 1 * ‖s.prod‖ :=
           mul_le_mul_of_nonneg_right (h w (Multiset.mem_cons_self ..)) (norm_nonneg _)
         _ ≤ 1 := by simpa using ih (fun r hr ↦ h r (Multiset.mem_cons_of_mem hr))

private lemma sum_bound (s : Multiset ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (roots : ∀ w ∈ s, ‖w‖ ≤ 1) (away : ∀ w ∈ s, z ≠ w) :
    (s.card : ℝ) + deficit ‖s.prod‖ ≤ 2 * (s.map (fun w ↦ z / (z - w))).sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp [deficit]
  | cons w s ih =>
    have h := roots w (Multiset.mem_cons_self ..)
    have hs (r) (hr : r ∈ s) := roots r (Multiset.mem_cons_of_mem hr)
    have prev := ih hs (fun r hr ↦ away r (Multiset.mem_cons_of_mem hr))
    have term := single_root hz h (away w (Multiset.mem_cons_self ..))
    have combine := deficit_mul (norm_nonneg _) h (norm_nonneg _) (prod_le s hs)
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.prod_cons, norm_mul,
      Multiset.map_cons, Multiset.sum_cons, Complex.add_re]; linarith

end DubininTuran

open DubininTuran in
/-- **Dubinin's coefficient-sensitive refinement of Turán's inequality.** Let $p$ have positive
degree $n$, leading coefficient $a_n$, constant coefficient $a_0$, and all roots in the closed
unit disk. At every $z$ with $|z|=1$ and $p(z)\ne0$,
$\Re(zp'(z)/p(z))\ge\tfrac12(n+(|a_n|-|a_0|)/(|a_n|+|a_0|))$.
Roots may repeat. The correction vanishes when $|a_0|=|a_n|$.

Source: N. A. Rather, D. R. Bhat and I. Dar, *Certain inequalities for the generalized polar
derivative of a polynomial*, 2025 preprint, read in
[arXiv:2510.02775v1](https://arxiv.org/pdf/2510.02775v1), §1, Theorem A (3), p. 1, where the
authors attribute the bound to V. N. Dubinin [5] (not read). -/
theorem dubinin_turan (p : ℂ[X]) (pos : 0 < p.natDegree) (roots : ∀ w ∈ p.roots, ‖w‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (nz : p.eval z ≠ 0) :
    ((p.natDegree : ℝ) + (‖p.leadingCoeff‖ - ‖p.coeff 0‖) /
      (‖p.leadingCoeff‖ + ‖p.coeff 0‖)) / 2 ≤ (z * p.derivative.eval z / p.eval z).re := by
  have split := IsAlgClosed.splits p
  have pn := ne_zero_of_natDegree_gt pos
  have away (w) (hw : w ∈ p.roots) : z ≠ w := by rintro rfl; exact nz (isRoot_of_mem_roots hw)
  have bound := sum_bound p.roots hz roots away
  have logd : z * p.derivative.eval z / p.eval z = (p.roots.map (fun w ↦ z / (z - w))).sum := by
    simp_rw [show ∀ w : ℂ, z / (z - w) = z * (1 / (z - w)) by intro w; ring]
    rw [Multiset.sum_map_mul_left, ← split.eval_derivative_div_eval_of_ne_zero nz]; ring
  have constant : ‖p.coeff 0‖ = ‖p.leadingCoeff‖ * ‖p.roots.prod‖ := by
    rw [split.coeff_zero_eq_leadingCoeff_mul_prod_roots]; simp
  have lc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr pn)
  have ratio : (‖p.leadingCoeff‖ - ‖p.coeff 0‖) / (‖p.leadingCoeff‖ + ‖p.coeff 0‖) =
      deficit ‖p.roots.prod‖ := by
    rw [constant]; unfold deficit; field_simp
  rw [ratio, logd, split.natDegree_eq_card_roots]; linarith

/-- **A sharpness family for Dubinin's bound.** For $0\le\rho\le1$ and $k\ge0$, the monic
polynomial $p=(X+1)^k(X+\rho)$ has degree $k+1$, constant coefficient $\rho$, and all its roots
in the closed unit disk. It is nonzero at $1$, where it attains the coefficient-sensitive bound.

Source: N. A. Rather, D. R. Bhat and I. Dar, *Certain inequalities for the generalized polar
derivative of a polynomial*, 2025 preprint, read in
[arXiv:2510.02775v1](https://arxiv.org/pdf/2510.02775v1), §1, Theorem A (3), p. 1, for the
bound attributed there to Dubinin [5] (not read). Equality for this family is proved here. -/
theorem dubinin_turan_sharp (k : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    let p : ℂ[X] := (X + C 1) ^ k * (X + C (ρ : ℂ))
    p.Monic ∧ p.natDegree = k + 1 ∧ p.coeff 0 = (ρ : ℂ) ∧
      (∀ w ∈ p.roots, ‖w‖ ≤ 1) ∧ p.eval 1 ≠ 0 ∧
      (p.derivative.eval 1 / p.eval 1).re = ((k : ℝ) + 1 + (1 - ρ) / (1 + ρ)) / 2 := by
  let x := (X + C 1 : ℂ[X]); let y := (X + C (ρ : ℂ))
  let p := x ^ k * y
  have mx : x.Monic := monic_X_add_C 1
  have my : y.Monic := monic_X_add_C _
  have ex : x.eval 1 = 2 := by norm_num [x]
  have ey : y.eval 1 = 1 + (ρ : ℂ) := by simp [y]
  have dx : x.derivative = 1 := by simp [x]
  have dy : y.derivative = 1 := by simp [y]
  have den : 1 + (ρ : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + ρ ≠ 0 by positivity)
  have ep : p.eval 1 ≠ 0 := by
    simp only [p, eval_mul, eval_pow, ex, ey]; exact mul_ne_zero (by norm_num) den
  have dr (j : ℕ) : (x ^ j).derivative.eval 1 = ((j : ℂ) / 2) * (x ^ j).eval 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, derivative_mul, eval_add, eval_mul, eval_mul, ih, dx, eval_one, eval_mul, ex]
      push_cast; ring
  refine ⟨(mx.pow k).mul my, ?_, ?_, ?_, ep, ?_⟩
  · change (x ^ k * y).natDegree = _; rw [natDegree_mul (pow_ne_zero _ mx.ne_zero) my.ne_zero,
      natDegree_pow, natDegree_X_add_C, natDegree_X_add_C]; simp
  · simp [coeff_zero_eq_eval_zero]
  · intro w hw
    rw [roots_mul ((mx.pow k).mul my).ne_zero, roots_pow, roots_X_add_C, roots_X_add_C] at hw
    simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_singleton] at hw
    rcases hw with h | h
    · simp_all
    · simpa [h, abs_of_nonneg h0] using h1
  · change (p.derivative.eval 1 / p.eval 1).re = _
    have eq : p.derivative.eval 1 / p.eval 1 = (k : ℂ) / 2 + 1 / (1 + (ρ : ℂ)) := by
      apply (div_eq_iff ep).mpr
      simp only [p, derivative_mul, eval_add, eval_mul, dr, dy, mul_one, ey]
      field_simp
    have realCast : (k : ℂ) / 2 + 1 / (1 + (ρ : ℂ)) =
        (((k : ℝ) / 2 + 1 / (1 + ρ) : ℝ) : ℂ) := by push_cast; rfl
    rw [eq, realCast, Complex.ofReal_re]; field_simp; ring

end Polynomial
