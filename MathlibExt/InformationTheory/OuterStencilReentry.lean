/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Raising curvature uncertainty first drops the outer observations, then brings them back.**
Predict the missing center of a five-site equally spaced profile using an affine-exact linear
estimate from the four other sites. The measurement noises are independent with variance one and
zero mean. The centered second difference at the missing site has magnitude at most $2K$; each
of the other two second differences has magnitude at most $K/2$. Write $q=K^2$. Let $t$ be the
total coefficient on the two outer sites and $s$ their right-minus-left weight. Among all real
coefficients (negative ones allowed), the largest mean squared error over the curvature box is
minimized uniquely. The optimal $s$ is zero. The optimal $t$ is positive below $q=1/3$, vanishes
throughout $[1/3,1]$, and becomes negative above one. At and above six it saturates at minus
one. In the positive regime the outer weight is $(2-6q)/(4+9q)$; between one and six it is
$(2-2q)/(4+q)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.1, p. 478, uses squared error to measure fidelity.
Proved here: the exact signed-weight transition for interpolation with nonuniform curvature bounds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem outer_stencil_reentry (q : ℝ) (qp : 0 ≤ q) :
    let bias:=fun t s : ℝ => |1+t|+(|t-s|+|t+s|)/4
    let risk:=fun t s : ℝ => ((1-t)^2+t^2+5*s^2)/2+q*(bias t s)^2
    let h:=if q<1/3 then (2-6*q)/(4+9*q) else if q≤1 then 0 else
      if q<6 then (2-2*q)/(4+q) else -1
    ∀ t s : ℝ,risk h 0≤risk t s ∧ (risk h 0=risk t s ↔ t=h ∧ s=0) := by
  intro bias risk h
  have triangle (t s : ℝ) : abs t * 2≤|t-s|+|t+s| := by
    have z:=abs_add_le (t-s) (t+s)
    rw [show t-s+(t+s)=t*2 by ring,abs_mul] at z; norm_num at z ⊢; exact z
  have bz t : bias t 0=|1+t|+|t|/2 := by simp [bias]; ring
  have support t s m (hi : m≤3/2) (mlo : 1/2≤m) : 1+m*t≤bias t s := by
    have z:=triangle t s; dsimp only [bias]; rcases le_or_gt 0 t with p|p
    · rw [abs_of_nonneg p] at z
      nlinarith only [z,le_abs_self (1+t),mul_le_mul_of_nonneg_right hi p]
    · rw [abs_of_neg p] at z
      nlinarith only [z,le_abs_self (1+t),mul_le_mul_of_nonpos_right mlo p.le]
  have cert (u b m : ℝ) (val : bias u 0=b) (bp : 0≤b)
      (lower : ∀ t s,b+m*(t-u)≤bias t s) (slope : 2*u-1+2*q*b*m=0) :
      ∀ t s : ℝ,risk u 0≤risk t s ∧ (risk u 0=risk t s ↔ t=u ∧ s=0) := by
    intro t s; have lb:=lower t s; have sd:=sq_nonneg (bias t s-b)
    have grad := mul_nonneg (mul_nonneg qp bp) (sub_nonneg.mpr lb)
    have e : (t-u)^2+5*s^2/2≤risk t s-risk u 0 := by
      dsimp only [risk]
      rw [val]; nlinarith only [mul_nonneg qp sd,grad,congrArg (fun a=>a*(t-u)) slope]
    refine ⟨by nlinarith only [e,sq_nonneg (t-u),sq_nonneg s],?_⟩; constructor
    · intro eq; rw [eq,sub_self] at e; constructor <;> by_contra ne
      · nlinarith only [e,sq_pos_of_ne_zero (sub_ne_zero.mpr ne),sq_nonneg s]
      · nlinarith only [e,sq_pos_of_ne_zero ne,sq_nonneg (t-u)]
    · rintro ⟨rfl,rfl⟩; rfl
  by_cases low : q<1/3
  · have bot : 0<4+9*q := by linarith
    have he : h=(2-6*q)/(4+9*q) := by simp only [h,low,ite_true]
    have hp : 0<h := he ▸ div_pos (by linarith) bot
    have base : h*(4+9*q)=2-6*q := (eq_div_iff bot.ne').mp he
    apply cert h (1+3*h/2) (3/2)
    · rw [bz,abs_of_nonneg hp.le,abs_of_nonneg (by linarith : 0≤1+h)]; ring
    · linarith only [hp]
    · intro t s; have z:=support t s (3/2) le_rfl (by norm_num); linarith only [z]
    · linear_combination base/2
  · by_cases flat : q≤1
    · have he : h=0 := by simp only [h,low,flat,ite_false,ite_true]
      rw [he]; have pos : 0<2*q := by linarith only [not_lt.mp low]
      apply cert 0 1 (1/(2*q)) (by norm_num [bz]) zero_le_one
      · intro t s; simp only [sub_zero]; apply support
        · rw [le_div_iff₀ pos]; linarith
        · rw [div_le_iff₀ pos]; linarith
      · field_simp [show q≠0 by intro e; rw [e] at pos; norm_num at pos]; norm_num
    · by_cases mid : q<6
      · have he : h=(2-2*q)/(4+q) := by simp only [h,low,flat,mid,ite_false,ite_true]
        have bot : 0<4+q := by linarith
        have base := (eq_div_iff bot.ne').mp he
        have neg : h<0 := he ▸ div_neg_of_neg_of_pos (by linarith only [not_le.mp flat]) bot
        have up : -1<h := by rw [he,lt_div_iff₀ bot]; linarith only [mid]
        apply cert h (1+h/2) (1/2)
        · rw [bz,abs_of_neg neg,abs_of_nonneg (by linarith : 0≤1+h)]; ring
        · linarith only [up]
        · intro t s; have z:=support t s (1/2) (by norm_num) le_rfl; linarith only [z]
        · linear_combination base/2
      · have he : h= -1 := by simp only [h,low,flat,mid,ite_false]
        rw [he]; have pos : 0<q := by linarith only [not_lt.mp mid]
        let m:=3/q; have mp : 0<m := div_pos (by norm_num) pos
        have mu : m≤1/2 := (div_le_iff₀ pos).mpr (by linarith only [not_lt.mp mid])
        apply cert (-1) (1/2) m (by norm_num [bz]) (by norm_num)
        · intro t s; have z:=triangle t s; dsimp only [bias]
          rcases le_or_gt 0 (t+1) with u|u
          · nlinarith only [z,neg_le_abs t,le_abs_self (1+t),mul_le_mul_of_nonneg_right mu u]
          · have cost:=mul_nonpos_of_nonneg_of_nonpos mp.le u.le
            nlinarith only [z,neg_le_abs t,neg_le_abs (1+t),cost,u]
        · dsimp only [m]; field_simp; ring

end InformationTheory
