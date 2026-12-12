/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Optimal duty for a periodically switched sensor with unequal relaxation rates.**
During the on phase a signal relaxes toward one at rate $a^2$; during the off phase it
relaxes toward zero at rate $b^2$, where $0<a<b$. The total period is $T>0$. In periodic
steady state the swing is $(1-u)(1-v)/(1-uv)$, with $u=e^{-a^2 x}$ and $v=e^{-b^2(T-x)}$
for an on duration $0<x<T$. The unique best split equates $2\sinh(a^2x/2)/a$ and
$2\sinh(b^2(T-x)/2)/b$. At that split the on phase has strictly less accumulated relaxation
($a^2x<b^2(T-x)$); simply equalizing the two decay exponents is not optimal.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation in a linear dynamical system.
Proved here: the contrast-maximizing duty split of a two-rate alternating readout.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem asymmetric_pulse_duty_design (a b T : ℝ) (ap : 0 < a) (ab : a < b) (tp : 0 < T) :
    let U := fun k t : ℝ => exp (-k^2*t)
    let F := fun x : ℝ => (1-U a x)*(1-U b (T-x))/(1-U a x*U b (T-x))
    let H := fun k t : ℝ => (exp (k^2*t/2)-exp (-(k^2*t/2)))/k
    ∃ x∈Ioo (0:ℝ) T,H a x=H b (T-x) ∧ a^2*x<b^2*(T-x) ∧
      ∀ t∈Ioo (0:ℝ) T,F t≤F x ∧ (F t=F x ↔ t=x) := by
  intro U F H; have bp := ap.trans ab
  let D := fun k t : ℝ => 1/(exp (k^2*t)-1)
  let C := fun t : ℝ => 1+D a t+D b (T-t)
  let J := fun t : ℝ => H a t-H b (T-t)
  have mono k (kp : 0<k) : StrictMono (H k) := by
    intro x y h; have l := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (sq_pos_of_pos kp))
      (by norm_num : (0:ℝ)<2)
    exact div_lt_div_of_pos_right (sub_lt_sub (exp_lt_exp.mpr l) (exp_lt_exp.mpr (neg_lt_neg l))) kp
  have hzero k : H k 0=0 := by simp [H]
  have hp k t (kp : 0<k) (tpos : 0<t) : 0<H k t := hzero k ▸ mono _ kp tpos
  have jm : StrictMono J := fun i j h => sub_lt_sub (mono _ ap h) (mono _ bp (sub_lt_sub_left h T))
  have jc : Continuous J := by dsimp only [J,H]; fun_prop
  have jl : J 0<0 := by dsimp only [J]; rw [hzero,sub_zero]; linarith only [hp _ _ bp tp]
  have jr : 0<J T := by dsimp only [J]; rw [sub_self,hzero,sub_zero]; exact hp _ _ ap tp
  obtain ⟨x,xi,jx⟩ := intermediate_value_Icc tp.le jc.continuousOn ⟨jl.le,jr.le⟩
  have x0 : 0<x := lt_of_le_of_ne xi.1 (fun e => jl.ne (e ▸ jx))
  have xT : x<T := lt_of_le_of_ne xi.2 (fun e => jr.ne' (e ▸ jx))
  have match₁ : H a x=H b (T-x) := sub_eq_zero.mp jx
  have ex k t (kp : 0<k) (ht : 0<t) : 0<exp (k^2*t)-1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (sq_pos_of_pos kp) ht))
  have cp t (it : t∈Ioo (0:ℝ) T) : 0<C t := by
    have l := one_div_pos.mpr (ex a t ap it.1)
    have h := one_div_pos.mpr (ex b (T-t) bp (sub_pos.mpr it.2))
    dsimp only [C,D]; linarith only [l,h]
  have inv t (it : t∈Ioo (0:ℝ) T) : F t=1/C t := by
    have l := ex a t ap it.1; have h := ex b (T-t) bp (sub_pos.mpr it.2)
    have n := cp t it; dsimp only [F,U,D,C] at n ⊢; rw [neg_mul,neg_mul,exp_neg,exp_neg]
    generalize exp (a^2*t)=u at l n ⊢
    generalize exp (b^2*(T-t))=v at h n ⊢
    have up : 0<u := by linarith only [l]
    have vp : 0<v := by linarith only [h]
    have g : u*v-1≠0 := ne_of_gt (by nlinarith only [l,h,mul_pos l h])
    field_simp [g]; ring
  have rate k t (kp : 0<k) (ht : 0<t) : HasDerivAt (D k) (-1/(H k t)^2) t := by
    have e := ex k t kp ht; have z := hp k t kp ht
    have der := (((((hasDerivAt_id t).const_mul (k^2)).exp).sub_const 1).inv e.ne')
    have sq : exp (k^2*t)=exp (k^2*t/2)^2 := by rw [←exp_nat_mul]; congr 1; ring
    convert der using 1
    · funext u; simp [D]
    · dsimp only [H] at z ⊢; rw [exp_neg] at z ⊢; simp only [id_eq,mul_one]; rw [sq] at e ⊢
      field_simp
  have der t (it : t∈Ioo (0:ℝ) T) : HasDerivAt C (1/(H b (T-t))^2-1/(H a t)^2) t := by
    have f := (rate b (T-t) bp (sub_pos.mpr it.2)).comp t ((hasDerivAt_id t).const_sub T)
    convert (((rate a t ap it.1).const_add 1).add f) using 1 <;> first | rfl | simp; ring
  have better t (it : t∈Ioo (0:ℝ) T) (ne : t≠x) : C x<C t := by
    rcases lt_or_gt_of_ne ne with h|h
    · apply strictAntiOn_of_deriv_neg (convex_Icc t x) _ _
        (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
      · intro u hu
        exact (der u ⟨it.1.trans_le hu.1,hu.2.trans_lt xT⟩).continuousAt.continuousWithinAt
      · rw [interior_Icc]; intro u hu; have iu : u∈Ioo (0:ℝ) T := ⟨it.1.trans hu.1,hu.2.trans xT⟩
        rw [(der _ iu).deriv]; apply sub_neg.mpr
        apply one_div_lt_one_div_of_lt (sq_pos_of_pos (hp _ _ ap iu.1))
        apply (sq_lt_sq₀ (hp _ _ ap iu.1).le (hp _ _ bp (sub_pos.mpr iu.2)).le).mpr
        have z := jm hu.2; rw [jx] at z; exact sub_neg.mp z
    · apply strictMonoOn_of_deriv_pos (convex_Icc x t) _ _
        (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
      · intro u hu
        exact (der u ⟨x0.trans_le hu.1,hu.2.trans_lt it.2⟩).continuousAt.continuousWithinAt
      · rw [interior_Icc]; intro u hu; have iu : u∈Ioo (0:ℝ) T := ⟨x0.trans hu.1,hu.2.trans it.2⟩
        rw [(der _ iu).deriv]; apply sub_pos.mpr
        apply one_div_lt_one_div_of_lt (sq_pos_of_pos (hp _ _ bp (sub_pos.mpr iu.2)))
        apply (sq_lt_sq₀ (hp _ _ bp (sub_pos.mpr iu.2)).le (hp _ _ ap iu.1).le).mpr
        have z := jm hu.1; rw [jx] at z; exact sub_pos.mp z
  refine ⟨x,⟨x0,xT⟩,match₁,?_,?_⟩
  · by_contra! h; have e := hp a x ap x0
    have l := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)
    have bound := sub_le_sub (exp_le_exp.mpr l) (exp_le_exp.mpr (neg_le_neg l))
    have z := (div_eq_iff ap.ne').mp (show H a x=(exp (a^2*x/2)-exp (-(a^2*x/2)))/a from rfl)
    have zz := (div_eq_iff bp.ne').mp match₁.symm
    nlinarith only [mul_pos e (sub_pos.mpr ab),bound,z,zz]
  · intro t it; by_cases ne : t=x
    · rw [ne]; simp
    · have lt : F t<F x := by
        rw [inv _ it,inv _ ⟨x0,xT⟩]; exact one_div_lt_one_div_of_lt (cp _ ⟨x0,xT⟩) (better _ it ne)
      exact ⟨lt.le,iff_of_false lt.ne ne⟩

end InformationTheory
