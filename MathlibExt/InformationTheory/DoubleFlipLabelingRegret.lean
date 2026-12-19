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

/-- **A fixed two-bit labeling can match the best loss-regret lottery only at one gap relation.**
Four equiprobable reconstruction levels have consecutive positive gaps $a,b,c$. Both bits
flip with the same marginal probability $0<p\le1/2$; the joint flip probability $q$ lies
in a known closed interval $[l,h]\subseteq[0,p]$ straddling $p/2$ strictly. A bijective
labeling assigns the double-flip mask one of the three perfect matchings of levels. Its
sum of two squared jumps is $L,M$ or $H$ below. A labeling lottery can attain any mean
matching cost $x$ between $L$ and $H$ by mixing their labelings. Compare the mean squared
error with the best labeling that knows $q$. The unique minimax mean balances endpoint
regrets, and a single labeling attains it exactly when
$(p-2l)ac=(2h-p)b(a+b+c)$. Thus the possibility of dispensing with randomization depends
on level geometry as well as the calibrated interval, not just the bit error rate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.35, p. 471, uses an additive binary error.
Proved here: the robust labeling criterion for a pair of flips with uncertain dependence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem double_flip_labeling_regret (a b c p l h : ℝ) (gap : 0 < a ∧ 0 < b ∧ 0 < c)
    (box : 0 < p ∧ p ≤ 1 / 2 ∧ 0 ≤ l ∧ 2 * l < p ∧ p < 2 * h ∧ h ≤ p) :
    let L := a^2+c^2; let M := (a+b)^2+(b+c)^2; let H := (a+b+c)^2+b^2
    let loss := fun q x : ℝ => ((p-q)*(L+M+H-x)+q*x)/2
    let reg := fun q x => loss q x-min (loss q L) (loss q H)
    let u := p-2*l; let v := 2*h-p; let X := (u*H+v*L)/(u+v)
    let R := u*v*(H-L)/(2*(u+v))
    (∀ x∈Set.Icc L H,(∀ q∈Set.Icc l h,reg q x≤R) ↔ x=X) ∧
      ((∃ x∈({L,M,H} : Set ℝ),∀ q∈Set.Icc l h,reg q x≤R) ↔ u*a*c=v*b*(a+b+c)) ∧
      (∀ x : ℝ, R≤max (reg l x) (reg h x)) := by
  intro L M H loss reg u v X R; obtain ⟨ap,bp,cp⟩ := gap
  obtain ⟨_,_,_,lp,ph,_⟩ := box
  have up : 0<u := sub_pos.mpr lp; have vp : 0<v := sub_pos.mpr ph
  have den := add_pos up vp; have lh : l≤h := by linarith
  have ml : M-L=2*b*(a+b+c) := by dsimp only [L,M]; ring
  have hm : H-M=2*a*c := by dsimp only [H,M]; ring
  have LM : L<M := by
    linarith only [ml,mul_pos (mul_pos (by norm_num : (0:ℝ)<2) bp) (by linarith : 0<a+b+c)]
  have MH : M<H := by linarith only [hm,mul_pos (mul_pos (by norm_num : (0:ℝ)<2) ap) cp]
  have LH := LM.trans MH
  have lo : (u+v)*(X-L)=u*(H-L) := by dsimp only [X]; field_simp; ring
  have hi : (u+v)*(H-X)=v*(H-L) := by dsimp only [X]; field_simp; ring
  have LX : L<X := by
    apply sub_pos.mp; apply pos_of_mul_pos_right _ den.le
    rw [lo]; exact mul_pos up (sub_pos.mpr LH)
  have XH : X<H := by
    apply sub_pos.mp; apply pos_of_mul_pos_right _ den.le
    rw [hi]; exact mul_pos vp (sub_pos.mpr LH)
  have left : u*(H-X)/2=R := by dsimp only [X,R]; field_simp; ring
  have right : v*(X-L)/2=R := by dsimp only [X,R]; field_simp; ring
  have diff q x y : loss q x-loss q y=(2*q-p)*(x-y)/2 := by dsimp only [loss]; ring
  have split q x : reg q x=max ((p-2*q)*(H-x)/2) ((2*q-p)*(x-L)/2) := by
    have minus (x y z : ℝ) : x-min y z=max (x-z) (x-y) := by
      rcases le_total y z with h|h
      · rw [min_eq_left h,max_eq_right (by linarith : x-z≤x-y)]
      · rw [min_eq_right h,max_eq_left (by linarith : x-y≤x-z)]
    dsimp only [reg]; rw [minus,diff,diff]; ring_nf
  have epL x : reg l x=u*(H-x)/2 := by
    rw [split,max_eq_left]; change (2*l-p)*(x-L)/2≤(p-2*l)*(H-x)/2
    nlinarith only [mul_pos (sub_pos.mpr lp) (sub_pos.mpr LH)]
  have epH x : reg h x=v*(x-L)/2 := by
    rw [split,max_eq_right]; change (p-2*h)*(H-x)/2≤(2*h-p)*(x-L)/2
    nlinarith only [mul_pos (sub_pos.mpr ph) (sub_pos.mpr LH)]
  have best x : (∀ q∈Set.Icc l h,reg q x≤R) ↔ x=X := by
    constructor
    · intro all; have low := all l ⟨le_rfl,lh⟩; have high := all h ⟨lh,le_rfl⟩
      rw [epL,←left] at low; rw [epH,←right] at high
      have l' := (mul_le_mul_iff_right₀ up).mp (show u*(H-x)≤u*(H-X) by linarith only [low])
      have h' := (mul_le_mul_iff_right₀ vp).mp (show v*(x-L)≤v*(X-L) by linarith only [high])
      linarith only [l',h']
    · rintro rfl q ⟨lq,qh⟩; rw [split]; apply max_le
      · rw [←left]; dsimp only [u]
        nlinarith only [mul_nonneg (sub_nonneg.mpr lq) (sub_nonneg.mpr XH.le)]
      · rw [←right]; dsimp only [v]
        nlinarith only [mul_nonneg (sub_nonneg.mpr qh) (sub_nonneg.mpr LX.le)]
  have mid : M=X ↔ u*a*c=v*b*(a+b+c) := by
    have eq : (u+v)*(X-M)=u*(H-M)-v*(M-L) := by dsimp only [X]; field_simp; ring
    rw [ml,hm] at eq; constructor
    · intro e; rw [←e] at eq; nlinarith only [eq]
    · intro e; have z : (u+v)*(X-M)=0 := by nlinarith only [eq,e]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left den.ne')).symm
  refine ⟨fun x _ => best x,⟨?_,?_⟩,?_⟩
  · rintro ⟨x,hx,all⟩; have eq := (best x).mp all; rcases hx with h|h|h
    · exact (LX.ne (h.symm.trans eq)).elim
    · exact mid.mp (h.symm.trans eq)
    · exact (XH.ne (eq.symm.trans h)).elim
  · intro e; exact ⟨M,by simp,(best M).mpr (mid.mpr e)⟩
  · intro x; rw [epL,epH]; rcases le_total x X with k|k
    · apply le_max_of_le_left; rw [←left]; nlinarith only [mul_nonneg up.le (sub_nonneg.mpr k)]
    · apply le_max_of_le_right; rw [←right]; nlinarith only [mul_nonneg vp.le (sub_nonneg.mpr k)]

end InformationTheory
