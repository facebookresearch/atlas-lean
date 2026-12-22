/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **A zero-truncated thinning survey switches which hidden batch size sets its retention floor.**
Original batches have one, two or three members, with positive probability of triples. Thin
independently with retention in $(0,1]$ and discard empty results. Let $u,v>0$ be the retained
two- and one-member frequencies divided by the three-member frequency. Possible retentions form
a closed interval with upper end one. At its lower end the hidden doubletons vanish if $u^2<3v$,
singletons vanish if $3v<u^2$, and both disappear at equality. Every larger allowed retention
has a unique strictly positive three-size law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent draws from a finite
alphabet with positive masses. The feasibility transition after thinning and discarding empty
batches is proved here. -/
theorem thinned_batch_hole_transition (u v : ℝ) (pu : 0 < u) (pv : 0 < v) :
    let A := fun t => (v+2*u+3)*t^2-(2*u+6)*t+3
    let B := fun t => (u+3)*t-3
    let fit := fun t a b c : ℝ => t∈Ioc (0:ℝ) 1 ∧ 0≤a ∧ 0≤b ∧ 0<c ∧ a+b+c=1 ∧
      (b*t^2+3*c*t^2*(1-t))/(c*t^3)=u ∧ (a*t+2*b*t*(1-t)+3*c*t*(1-t)^2)/(c*t^3)=v
    ∃ m∈Ioo (0:ℝ) 1,(∀ t a b c,fit t a b c ↔ t∈Icc m 1 ∧
      c=1/(1+A t+B t) ∧ a=c*A t ∧ b=c*B t) ∧
        (B m=0 ↔ u^2≤3*v) ∧ (A m=0 ↔ 3*v≤u^2) ∧ (∀ t∈Ioc m 1,0<A t ∧ 0<B t) := by
  intro A B fit; let L := 3/(u+3); let k := v+2*u+3; let h := (u+3)/k
  have pk : 0<k := by dsimp only [k]; positivity
  have ph : 0<h := div_pos (by positivity) pk
  have hh : h<1 := (div_lt_one pk).mpr (by dsimp only [k]; linarith only [pu,pv])
  have pl : 0<L := div_pos (by norm_num) (by positivity)
  have lu : L<1 := (div_lt_one (by positivity)).mpr (by linarith only [pu])
  have lin t : 0≤B t ↔ L≤t := by
    dsimp only [B,L]; rw [div_le_iff₀ (by positivity)]
    constructor <;> intro e <;> linarith only [e]
  have flat : (u+3)^2*A L=3*(3*v-u^2) := by dsimp only [A,L]; field_simp; ring
  have side : h≤L ↔ u^2≤3*v := by
    dsimp only [h,L]; rw [div_le_div_iff₀ pk (by positivity)]; dsimp only [k]
    constructor <;> intro e <;> nlinarith only [e]
  have mono : StrictMonoOn A (Ici h) := by
    intro x hx y hy xy; have val : k*h=u+3 := mul_div_cancel₀ _ pk.ne'
    have q : 0<k*(y+x)-2*(u+3) := by
      nlinarith only [val,mul_pos pk (sub_pos.mpr xy),mul_nonneg pk.le (sub_nonneg.mpr hx)]
    dsimp only [A]; dsimp only [k] at q; nlinarith only [mul_pos (sub_pos.mpr xy) q]
  have down : AntitoneOn A (Iic h) := by
    intro x hx y hy xy; have val : k*h=u+3 := mul_div_cancel₀ _ pk.ne'
    have q : 0≤2*(u+3)-k*(y+x) := by
      nlinarith only [val,mul_nonneg pk.le (sub_nonneg.mpr hy), mul_nonneg pk.le
        (sub_nonneg.mpr xy)]
    dsimp only [A]; dsimp only [k] at q; nlinarith only [mul_nonneg (sub_nonneg.mpr xy) q]
  have alb : (A L=0 ↔ 3*v=u^2) ∧ (0≤A L ↔ u^2≤3*v) := by
    have pos : 0<(u+3)^2 := by positivity
    constructor
    · constructor <;> intro e
      · rw [e,mul_zero] at flat; linarith only [flat]
      · apply (mul_left_cancel₀ pos.ne'); rw [flat,mul_zero,e]; ring
    · rw [←mul_nonneg_iff_of_pos_left pos,flat]; constructor <;> intro e <;> linarith only [e]
  have choose : ∃ m∈Ioo (0:ℝ) 1,(∀ t,0≤A t ∧ 0≤B t ↔ m≤t) ∧
      (B m=0 ↔ u^2≤3*v) ∧ (A m=0 ↔ 3*v≤u^2) ∧ ∀ t,m<t → 0<A t ∧ 0<B t := by
    have bl : B L=0 := by dsimp only [B,L]; field_simp; ring
    have bpos t (lt : L<t) : 0<B t := by
      dsimp only [B]; have e := (div_lt_iff₀ (by positivity)).mp lt; linarith only [e]
    by_cases less : u^2≤3*v
    · have pos := alb.2.mpr less; have hle := side.mpr less
      refine ⟨L,⟨pl,lu⟩,fun t => ?_,by simp [bl,less],?_,fun t lt => ⟨pos.trans_lt (mono hle
        (hle.trans lt.le) lt),bpos _ lt⟩⟩
      · rw [lin]; exact ⟨And.right,fun l => ⟨pos.trans (mono.monotoneOn hle (hle.trans l) l),l⟩⟩
      · rw [alb.1]; exact ⟨fun e => e.le,fun l => le_antisymm l less⟩
    · have lt := lt_of_not_ge less; have lh := lt_of_not_ge (mt side.mp less)
      have bot : A h<0 := (down lh.le le_rfl lh.le).trans_lt (lt_of_not_ge (mt alb.2.mp less))
      have top : 0<A 1 := by dsimp only [A]; linarith only [pv]
      obtain ⟨m,hm,root⟩ := intermediate_value_Icc hh.le (f := A) (by dsimp only [A]; fun_prop)
        (show (0:ℝ)∈Icc (A h) (A 1) from ⟨bot.le,top.le⟩)
      have hm0 := lt_of_le_of_ne hm.1 (fun eq => bot.ne (eq ▸ root))
      have hi := lt_of_le_of_ne hm.2 (fun eq => top.ne' (eq ▸ root))
      have lm := lh.trans hm0
      refine ⟨m,⟨ph.trans hm0,hi⟩,?_,by simp [(bpos _ lm).ne',less],by simp [root,lt.le],?_⟩
      · intro t; rw [lin]; constructor
        · rintro ⟨p,tl⟩; by_contra! tm; by_cases low : t≤h
          · have q := down lh.le low tl; linarith only [q,p,lt_of_not_ge (mt alb.2.mp less)]
          · have q := mono (le_of_not_ge low) hm.1 tm; linarith only [q,p,root]
        · intro mt; exact ⟨root ▸ mono.monotoneOn hm.1 (hm.1.trans mt) mt,lm.le.trans mt⟩
      · intro t gt; exact ⟨root ▸ mono hm.1 (hm.1.trans gt.le) gt,bpos _ (lm.trans gt)⟩
  obtain ⟨m,hm,band,lo,hi,pos⟩ := choose
  refine ⟨m,hm,?_,lo,hi,fun t ht => pos t ht.1⟩; intro t a b c; constructor
  · rintro ⟨pt,na,nb,pc,sum,one,two⟩; have pp := pt.1
    have e := (div_eq_iff (mul_pos pc (pow_pos pp 3)).ne').mp one
    have f := (div_eq_iff (mul_pos pc (pow_pos pp 3)).ne').mp two
    have br : b=c*B t := by
      apply mul_right_cancel₀ (pow_pos pp 2).ne'; dsimp only [B]; linear_combination e
    have ar : a=c*A t := by
      apply mul_right_cancel₀ (pow_pos pp 3).ne'; dsimp only [A]
      linear_combination t^2*f-2*t*(1-t)*e
    have nA := nonneg_of_mul_nonneg_right (ar ▸ na) pc
    have nB := nonneg_of_mul_nonneg_right (br ▸ nb) pc
    have den : 0<1+A t+B t := by linarith only [nA,nB]
    refine ⟨⟨(band t).mp ⟨nA,nB⟩,pt.2⟩,(eq_div_iff den.ne').mpr (by nlinarith only [sum,ar,br]),
      ar,br⟩
  · rintro ⟨ht,rfl,rfl,rfl⟩; have n := (band t).mpr ht.1; have pt := hm.1.trans_le ht.1
    have den : 0<1+A t+B t := by linarith only [n.1,n.2]
    refine ⟨⟨pt,ht.2⟩,mul_nonneg (one_div_pos.mpr den).le n.1,mul_nonneg
      (one_div_pos.mpr den).le n.2,one_div_pos.mpr den,?_,?_,?_⟩
    · field_simp [den.ne']; ring
    · field_simp [den.ne',pt.ne']; dsimp only [B]; ring
    · field_simp [den.ne',pt.ne']; dsimp only [A,B]; ring

end MathlibExt.Probability
