/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Repeated reciprocal address jitter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluations as code symbols. The
repeat-pass calibration with unknown reciprocal dilations and site offsets is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ReciprocalScalePassCalibration
open Polynomial Finset

/-- **Mean symbol polynomial after repeated reciprocal address jitter.** A single
pass independently scales the input by $r$ with chance $1-p$ and by its reciprocal
with chance $p$. Coefficient $k$ is multiplied by its mean scale to the $j$th power
after $j$ passes. The finite coefficient array ends at degree $d$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluation words. This stochastic
dilation readout for repeated independent passes is defined here. -/
noncomputable def pass (d j : ℕ) (r p : ℝ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k∈range (d+1),C (a k*((1-p)*r^k+p/r^k)^j)*X^k

/-- **Zero, one and two passes recover reciprocal jitter despite fixed site offsets.**
On more than $d$ distinct real sites read the three pass counts with one shared
additive offset at each site. Both dilations exceed one and the reciprocal branch
has positive probability below one half. The reference has live linear and quadratic
coefficients. These hypotheses recover both jitter parameters and every positive-degree
coefficient through $d$. Only the constant coefficient can trade against the offsets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by their evaluations. The reciprocal
mixture, unknown site biases and finite-pass identifiability criterion are derived here. -/
theorem calibrate (d : ℕ) (S : Finset ℝ) (a b : ℕ → ℝ) (f g : ℝ → ℝ) (r p R P : ℝ)
    (size : 2 ≤ d ∧ d < S.card) (rates : 1 < r ∧ 1 < R)
    (mix : 0 < p ∧ p < 1 / 2 ∧ 0 < P ∧ P < 1 / 2) (active : a 1 * a 2 ≠ 0) :
    (∀ j≤2,∀ x∈S,(pass d j r p a).eval x+f x=(pass d j R P b).eval x+g x) ↔
      r=R ∧ p=P ∧ (∀ k,0 < k → k≤d → a k=b k) ∧ ∀ x∈S,a 0+f x=b 0+g x := by
  classical
  let l := fun (r p : ℝ) k ↦ (1-p)*r^k+p/r^k
  have coeff (j k : ℕ) r p a : (pass d j r p a).coeff k=
      if k≤d then a k*(l r p k)^j else 0 := by
    dsimp only [pass,l]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; simp
  have deg j r p a : (pass d j r p a).natDegree≤d := natDegree_le_iff_coeff_eq_zero.mpr
    (fun k hk ↦ by rw [coeff,ite_eq_right (by omega)])
  have cancel (j : ℕ) {r p R P : ℝ} {a b : ℕ → ℝ}
      (h : ∀ x∈S,(pass d j r p a-pass d 0 r p a).eval x=(pass d j R P b-pass d 0 R P b).eval x) :
      pass d j r p a-pass d 0 r p a=pass d j R P b-pass d 0 R P b := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:ℝ)) Subtype.val_injective
      (fun i ↦ h _ i.2)
    simp only [Fintype.card_coe]; apply lt_of_le_of_lt _ size.2; apply max_le
    all_goals exact (natDegree_sub_le _ _).trans (max_le (deg ..) (deg ..))
  have live r p (hr : 1<r) (hp : 0<p ∧ p<1/2) k (hk : 0 < k) : 1<l r p k := by
    have big := one_lt_pow₀ hr hk.ne'; let t := r^k; change 1<t at big
    change 1<(1-p)*t+p/t; have pt : 0<t := by linarith
    have fac : 0<(t-1)*((1-p)*t-p) := by
      apply mul_pos (sub_pos.mpr big)
      nlinarith only [mul_pos (show 0<1-p by linarith) (sub_pos.mpr big),hp.2]
    have e : 1*t<((1-p)*t+p/t)*t := by rw [add_mul,div_mul_cancel₀ _ pt.ne']; nlinarith only [fac]
    exact lt_of_mul_lt_mul_right e pt.le
  obtain ⟨pr,pR⟩ := rates; obtain ⟨pp,lp,pP,lP⟩ := mix
  have pr0 : 0<r := by linarith
  have pR0 : 0<R := by linarith
  constructor
  · intro obs
    have delta j (hj : j≤2) k (hk : k≤d) : a k*((l r p k)^j-1)=b k*((l R P k)^j-1) := by
      have eq := cancel j (r:=r) (p:=p) (R:=R) (P:=P) (a:=a) (b:=b) (by
        intro x hx; rw [eval_sub,eval_sub]; linarith only [obs j hj x hx,obs 0 (by omega) x hx])
      have e := congrArg (fun z : ℝ[X] ↦ z.coeff k) eq
      simp only [coeff_sub,coeff,hk,↓reduceIte,pow_zero,mul_one] at e; linear_combination e
    have moment k (hk : 0 < k) (kd : k≤d) (nz : a k≠0) : l r p k=l R P k := by
      have e := delta 1 (by omega) k kd; simp only [pow_one] at e
      have f := delta 2 le_rfl k kd
      apply mul_left_cancel₀ (mul_ne_zero nz (sub_ne_zero.mpr (live r p pr ⟨pp,lp⟩ k hk).ne'))
      linear_combination f-(l R P k+1)*e
    have one := moment 1 (by omega) (by omega) (left_ne_zero_of_mul active)
    have two := moment 2 (by omega) size.1 (right_ne_zero_of_mul active)
    have recurrence r p (h : 0<r) : l r p 2+1=(r+1/r)*l r p 1 := by dsimp [l]; field_simp; ring
    have sym : r+1/r=R+1/R := by
      apply mul_right_cancel₀ (show l r p 1≠0 by linarith only [live r p pr ⟨pp,lp⟩ 1 (by omega)])
      linear_combination two-recurrence r p pr0+recurrence R P pR0-(R+1/R)*one
    field_simp at sym; have rr : r=R := by
      apply mul_right_cancel₀ (show r*R-1≠0 by nlinarith only [mul_pos (sub_pos.mpr pr) pR0,pR])
      linear_combination sym
    subst R; have prob : p=P := by
      dsimp only [l,pow_one] at one; field_simp at one
      apply mul_right_cancel₀ (show 1-r^2≠0 by
        nlinarith only [mul_pos (sub_pos.mpr pr) (show 0<r+1 by linarith)])
      linear_combination one
    subst P
    have same k (hk : 0<k) (kd : k≤d) : a k=b k := by
      have e := delta 1 (by omega) k kd; rw [pow_one] at e
      exact mul_right_cancel₀ (sub_ne_zero.mpr (live r p pr ⟨pp,lp⟩ k hk).ne') e
    have gap j : pass d j r p a-pass d j r p b=C (a 0-b 0) := by
      ext k; rw [coeff_sub,coeff,coeff,coeff_C]; cases k with
      | zero => simp [l]
      | succ k => by_cases h : k+1≤d <;> simp [h,fun hh ↦ same (k+1) (by omega) hh]
    refine ⟨rfl,rfl,same,?_⟩; intro x hx; have e := congrArg (eval x) (gap 0)
    simp only [eval_sub,eval_C] at e; linarith only [e,obs 0 (by omega) x hx]
  · rintro ⟨rfl,rfl,same,base⟩ j _ x hx
    have eq : pass d j r p a-pass d j r p b=C (a 0-b 0) := by
      ext k; rw [coeff_sub,coeff,coeff,coeff_C]; cases k with
      | zero => simp [l]
      | succ k => by_cases h : k+1≤d <;> simp [h,fun hh ↦ same (k+1) (by omega) hh]
    have e := congrArg (eval x) eq; simp only [eval_sub,eval_C] at e; linarith only [e,base x hx]

end MathlibExt.InformationTheory.ReciprocalScalePassCalibration
