/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **One named release separates all tied redraw clocks with half survival.**
Two independent binary scores have success chances $(1-u)/2,(1+v)/2$ with $0<v<u<1$;
redraw the left score on a tie with probability $0<w<1$, otherwise redraw the right score.
Use the same rule with independent choices until the tie breaks. Suppose the probability of
another tie after the first redraw, conditional on an initial tie, is one half. Fix the
initial tie probability $(1-P)/2$ for $0<P<1$. The entire unlabelled tie survival curve then
admits exactly the fits $uv=P$, $w=v/(u+v)$ in the stated domain. Every $\sqrt P<u<1$
occurs. Among these fits the raw chance of an initial tie followed immediately by a left win
is strictly decreasing in $u$ and therefore separates all of them. Neither tied score value
is used as a label.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces independent finite-coordinate draws.
The half-survival tie-clock classification is derived here. -/
theorem half_survival_tie_redraw (P : ℝ) (hP : P ∈ Ioo (0 : ℝ) 1) :
    let T := fun u v w (n : ℕ) =>
      ((1-u)*(1+v)/4)*((1+v-w*(u+v))/2)^n+((1+u)*(1-v)/4)*((1-v+w*(u+v))/2)^n
    let L := fun u v w : ℝ => (1-u)*(1+v)/4*(1-w)*((1-v)/2)+(1+u)*(1-v)/4*w*((1-u)/2)
    let fit := fun u v w : ℝ => 0<v ∧ v<u ∧ u<1 ∧ w∈Ioo (0:ℝ) 1 ∧
      T u v w 0=(1-P)/2 ∧ T u v w 1=(1-P)/4
    (∀ u v w,fit u v w ↔ u∈Ioo (Real.sqrt P) 1 ∧ v=P/u ∧ w=v/(u+v)) ∧
      (∀ u∈Ioo (Real.sqrt P) 1,∃ v w,fit u v w) ∧
      ∀ u v w,fit u v w → (∀ n,T u v w n=(1-P)/2*(1/2)^n) ∧
        ∀ a b c,fit a b c → u<a → L a b c<L u v w := by
  intro T L fit; have sq := Real.sq_sqrt hP.1.le; have rp := Real.sqrt_pos.mpr hP.1
  have inv u v w : fit u v w ↔ u∈Ioo (Real.sqrt P) 1 ∧ v=P/u ∧ w=v/(u+v) := by
    constructor
    · rintro ⟨pv,vu,u1,pw,t0,t1⟩; have pu := pv.trans vu
      dsimp only [T] at t0 t1
      have prod : u*v=P := by linear_combination -2*t0
      have zero : (u-v)*(w*(u+v)-v)=0 := by linear_combination 4*t1-2*t0
      have ww := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr vu.ne'))
      refine ⟨⟨?_,u1⟩,(eq_div_iff pu.ne').mpr (by linear_combination prod),
        (eq_div_iff (add_pos pu pv).ne').mpr ww⟩
      by_contra! h
      nlinarith only [mul_self_le_mul_self pu.le h,sq,prod,mul_pos pu (sub_pos.mpr vu)]
    · rintro ⟨⟨ru,u1⟩,vdef,wdef⟩; have pu := rp.trans ru
      have pv : 0<v := vdef ▸ div_pos hP.1 pu
      have prod := (eq_div_iff pu.ne').mp vdef
      have vu : v<u := by
        apply (mul_lt_mul_iff_left₀ pu).mp
        nlinarith only [sq,mul_self_lt_mul_self rp.le ru,prod]
      have den := add_pos pu pv; have ww := (eq_div_iff den.ne').mp wdef
      refine ⟨pv,vu,u1,⟨wdef ▸ div_pos pv den,wdef ▸ (div_lt_one den).mpr (by linarith)⟩,?_,?_⟩
      · dsimp only [T]; linear_combination -prod/2
      · dsimp only [T]; rw [ww]; linear_combination -prod/4
  refine ⟨inv,fun u hu => ⟨P/u,_,(inv _ _ _).mpr ⟨hu,rfl,rfl⟩⟩,?_⟩
  intro u v w f; obtain ⟨_,vdef,wdef⟩ := (inv _ _ _).mp f; have pv := f.1; have vu := f.2.1
  have pu := pv.trans vu; have prod := (eq_div_iff pu.ne').mp vdef
  have den := add_pos pu pv; have ww := (eq_div_iff den.ne').mp wdef
  constructor
  · intro n; dsimp only [T]; rw [ww,show (1+v-v)/2=1/2 by ring,show (1-v+v)/2=1/2 by ring]
    linear_combination -((1/2:ℝ)^n)*prod/2
  · intro a b c F ua; have pb := F.1; have ba := F.2.1; have pa := pb.trans ba
    obtain ⟨_,bdef,cdef⟩ := (inv _ _ _).mp F; have ab := (eq_div_iff pa.ne').mp bdef
    have ss : u+v<a+b := by
      apply (mul_lt_mul_iff_left₀ pa).mp
      nlinarith only [mul_pos (sub_pos.mpr ua) (sub_pos.mpr (vu.trans ua)),prod,ab]
    have value x y t (d : 0<x+y) (pr : y*x=P) (tdef : t=y/(x+y)) :
        8*L x y t=1-P-(x+y)+2*P*(1+P)/(x+y) := by
      rw [tdef,←pr]; dsimp only [L]; field_simp [d.ne']; ring
    have price := mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) hP.1) (by linarith only [hP.1] : 0<1+P)
    have less := div_lt_div_of_pos_left price den ss
    linarith only [value u v w den prod wdef,value a b c (add_pos pa pb) ab cdef,less,ss]

end MathlibExt.Probability
