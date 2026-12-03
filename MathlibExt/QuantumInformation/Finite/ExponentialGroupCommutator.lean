/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
import MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula
import Mathlib.Tactic.NoncommRing

/-!
# Cubic error of a group commutator of exponentials

Dawson and Nielsen, *The Solovay–Kitaev algorithm*, §5.2, Lemma 3,
https://arxiv.org/abs/quant-ph/0505030. The norm is the Euclidean operator norm.
The estimate below supplies a universal constant, not a sharp numerical coefficient.
-/

open NormedSpace
open MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula
open scoped Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.Finite

private abbrev bracket {A : Type*} [Ring A] (x y : A) := x * y - y * x

private lemma bracket_bound {A : Type*} [NormedRing A] (x y : A) :
    ‖bracket x y‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  exact (norm_sub_le ..).trans (((add_le_add (norm_mul_le x y) (norm_mul_le y x))).trans_eq
    (by ring))

private lemma first_order {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    [NormOneClass A] (x : A) {δ : ℝ} (hx : ‖x‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖exp x - 1 - x‖ ≤ Real.exp 1 * δ ^ 2 ∧ ‖exp x - 1‖ ≤ (1 + Real.exp 1) * δ := by
  have h₀ := (norm_nonneg x).trans hx
  have hr := (norm_exp_sub_one_sub_id_le x).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx 2) (Real.exp_le_exp.2 (hx.trans hδ))
      (Real.exp_pos _).le (sq_nonneg _))
  have hs : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg h₀ (sub_nonneg.2 hδ)]
  refine ⟨by simpa [mul_comm] using hr, ?_⟩
  have ht := norm_add_le (exp x - 1 - x) x
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add (hr.trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)) hx)
    |>.trans_eq (by ring))

private lemma skew_exp_norm {n : ℕ} [NeZero n] (F : Matrix (Fin n) (Fin n) ℂ)
    (hF : F.IsHermitian) : ‖exp (-(Complex.I • F))‖ ≤ 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  apply le_of_eq
  apply CStarRing.norm_of_mem_unitary
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp [star_smul, hF.star_eq, neg_smul]

private noncomputable def errConstant : ℝ :=
  2 * Real.exp 1 * (1 + Real.exp 1) + 2 * Real.exp 1 + 4 * (1 + Real.exp 1) + 4 * Real.exp 2

private lemma mul_bound {A : Type*} [NormedRing A] {a b : A} {s t : ℝ}
    (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul_le ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma bracket_error {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    [NormOneClass A] (x y : A) {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) (hδ : δ ≤ 1) :
    ‖bracket (exp x) (exp y) - bracket x y‖ ≤
      (2 * Real.exp 1 * (1 + Real.exp 1) + 2 * Real.exp 1) * δ ^ 3 := by
  have hr := first_order x hx hδ
  have hs := first_order y hy hδ
  have identity : bracket (exp x) (exp y) - bracket x y =
      bracket (exp x - 1 - x) (exp y - 1) + bracket x (exp y - 1 - y) := by
    unfold bracket
    noncomm_ring
  rw [identity]
  refine (norm_add_le ..).trans ((add_le_add (bracket_bound ..) (bracket_bound ..)).trans ?_)
  have h₀ := (norm_nonneg x).trans hx
  have ha := mul_le_mul hr.1 hs.2 (norm_nonneg _) ((norm_nonneg _).trans hr.1)
  have hb := mul_le_mul hx hs.1 (norm_nonneg _) h₀
  linarith only [ha, hb]

private lemma inv_tail {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    [NormOneClass A] (x y : A) {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) (hδ : δ ≤ 1)
    (hx' : ‖exp (-x)‖ ≤ 1) (hy' : ‖exp (-y)‖ ≤ 1) :
    ‖exp (-x) * exp (-y)‖ ≤ 1 ∧ ‖exp (-x) * exp (-y) - 1‖ ≤ 2 * (1 + Real.exp 1) * δ := by
  have ha := (first_order (-x) ((norm_neg x).trans_le hx) hδ).2
  have hb := (first_order (-y) ((norm_neg y).trans_le hy) hδ).2
  refine ⟨(mul_bound hx' hy').trans_eq (one_mul _), ?_⟩
  have he : exp (-x) * exp (-y) - 1 = (exp (-x) - 1) * exp (-y) + (exp (-y) - 1) := by
    noncomm_ring
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add (mul_bound ha hy') hb).trans_eq (by ring))

private lemma comm_exp_error {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    [NormOneClass A] (x y : A) {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) (hδ : δ ≤ 1)
    (hx' : ‖exp (-x)‖ ≤ 1) (hy' : ‖exp (-y)‖ ≤ 1) :
    ‖exp x * exp y * exp (-x) * exp (-y) - exp (bracket x y)‖ ≤ errConstant * δ ^ 3 := by
  let t := exp (-x) * exp (-y)
  have ht := inv_tail x y hx hy hδ hx' hy'
  have h₀ := (norm_nonneg x).trans hx
  have hq : ‖bracket x y‖ ≤ 2 * δ ^ 2 :=
    (bracket_bound x y).trans (by rw [pow_two]; gcongr)
  have hδ₂ : δ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ h₀ hδ 2
  have hR : ‖exp (bracket x y) - 1 - bracket x y‖ ≤ 4 * Real.exp 2 * δ ^ 3 := by
    refine (norm_exp_sub_one_sub_id_le _).trans ?_
    have hn : ‖bracket x y‖ ≤ 2 := hq.trans (by linarith only [hδ₂])
    have hv := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq 2) (Real.exp_le_exp.2 hn)
      (Real.exp_pos _).le (sq_nonneg _)
    have h4 : δ ^ 4 ≤ δ ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hδ
    exact hv.trans (by nlinarith only [mul_le_mul_of_nonneg_right h4 (Real.exp_pos 2).le])
  have cancel (z : A) : exp z * exp (-z) = 1 := by
    rw [← exp_add_of_commute (Commute.refl z).neg_right, add_neg_cancel, exp_zero]
  have hyx : exp y * exp x * t = 1 := by
    dsimp [t]
    rw [← mul_assoc, mul_assoc (exp y) (exp x), cancel, mul_one, cancel]
  have he : exp x * exp y * exp (-x) * exp (-y) - exp (bracket x y) =
      (bracket (exp x) (exp y) - bracket x y) * t + bracket x y * (t - 1) -
      (exp (bracket x y) - 1 - bracket x y) := by
    rw [mul_assoc (exp x * exp y), ← show t = exp (-x) * exp (-y) from rfl]
    unfold bracket
    linear_combination (norm := noncomm_ring) hyx
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add (norm_add_le ..) hR).trans ?_)
  have h1 := mul_bound (bracket_error x y hx hy hδ) ht.1
  have h2 := mul_bound hq ht.2
  unfold errConstant
  linarith only [h1, h2]

/-- **Exponential group commutator, cubic approximation.** For Hermitian `F` and `G` of
Euclidean operator norms less than `δ ≤ 1`, the product of the four exponentials approximates
`exp (-(F * G - G * F))` within `C * δ ^ 3`. The same positive constant works in every
matrix dimension; no value near the optimal constant is asserted. -/
public theorem exists_cubic_exponential_commutator_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (F G : Matrix (Fin n) (Fin n) ℂ), F.IsHermitian → G.IsHermitian →
      ∀ δ : ℝ, ‖F‖ < δ → ‖G‖ < δ → δ ≤ 1 →
        ‖exp (Complex.I • F) * exp (Complex.I • G) * exp (-(Complex.I • F)) *
          exp (-(Complex.I • G)) - exp (-(F * G - G * F))‖ ≤ C * δ ^ 3 := by
  refine ⟨errConstant, by unfold errConstant; positivity, ?_⟩
  intro n F G hF hG δ hFδ hGδ hδ
  have h₀ : 0 ≤ δ := (norm_nonneg F).trans hFδ.le
  cases n with
  | zero =>
    rw [Subsingleton.elim (_ - _ : Matrix (Fin 0) (Fin 0) ℂ) 0, norm_zero]
    unfold errConstant
    positivity
  | succ n =>
    let _ := NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    have he : bracket (Complex.I • F) (Complex.I • G) = -(F * G - G * F) := by
      simp [bracket, smul_smul, Complex.I_mul_I, sub_eq_add_neg, add_comm]
    rw [← he]
    apply comm_exp_error _ _ _ _ hδ (skew_exp_norm F hF) (skew_exp_norm G hG)
    · simpa [norm_smul] using hFδ.le
    · simpa [norm_smul] using hGδ.le

end MathlibExt.QuantumInformation.Finite
