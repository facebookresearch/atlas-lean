/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **One tail and a global mean calibrate a hidden asymmetric Laplace mode.**
With mode below the zero cutoff, the retained mass $s\in(0,1)$ and mean excess $b>0$ specify
the visible exponential branch but not the left scale. The population mean $m$ fixes
both hidden parameters exactly in the open interval below. As the left scale tends to
zero, the mean loses sensitivity quadratically in the left-to-right scale ratio.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for expectation identities for a sign
observation. The one-sided tail and population-mean calibration for an asymmetric Laplace signal
is proved here. -/
theorem one_tail_laplace_mean_fit (s b m : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (pb : 0 < b) :
    let fit := fun a t : ℝ => 0<a ∧ t<0 ∧ b/(a+b)*exp (t/b)=s ∧ t+b-a=m
    ((∃ a t,fit a t) ↔ m/b∈Ioo (2-1/s) (1+log s)) ∧
      (∀ a t A T : ℝ,fit a t → fit A T → a=A ∧ t=T) ∧
        ∀ a t : ℝ,fit a t → let x := 1+a/b
          (sqrt x-1)^2≤1+log s-m/b ∧ 1+log s-m/b≤(x-1)^2/x := by
  intro fit; let F := fun x : ℝ => log (s*x)+2-x
  have ps := hs.1; have endgt : 1<1/s := (one_lt_div ps).mpr hs.2
  have df x (px : 0<x) : HasDerivAt F (1/x-1) x := by
    have de := ((((hasDerivAt_id x).const_mul s).log (mul_pos ps px).ne').add_const 2).sub
      (hasDerivAt_id x)
    convert de using 1
    · funext y; rfl
    · dsimp; field_simp
  have cf : ContinuousOn F (Icc 1 (1/s)) := fun x hx =>
    (df x (by linarith only [hx.1] : 0<x)).continuousAt.continuousWithinAt
  have dec : StrictAntiOn F (Icc 1 (1/s)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cf; intro x hx; rw [interior_Icc] at hx
    have px : 0<x := by linarith only [hx.1]
    rw [(df x px).deriv]; exact sub_neg.mpr ((div_lt_one px).mpr hx.1)
  have left : F 1=1+log s := by dsimp only [F]; rw [mul_one]; ring
  have right : F (1/s)=2-1/s := by dsimp only [F]; rw [mul_one_div_cancel ps.ne',log_one]; ring
  have read a t (h : fit a t) : let x := 1+a/b
      x∈Ioo 1 (1/s) ∧ t=b*log (s*x) ∧ F x=m/b := by
    intro x; obtain ⟨pa,pt,eq,mean⟩ := h
    have xp : 1<x := by dsimp only [x]; linarith only [div_pos pa pb]
    have ret : exp (t/b)=s*x := by dsimp only [x]; field_simp at eq ⊢; linear_combination eq
    have xl : x<1/s := by
      apply (lt_div_iff₀ ps).mpr; rw [mul_comm,←ret]
      exact exp_lt_one_iff.mpr (div_neg_of_neg_of_pos pt pb)
    have logeq : log (s*x)=t/b := by rw [←ret,log_exp]
    refine ⟨⟨xp,xl⟩,by rw [logeq]; field_simp,?_⟩
    dsimp only [F]; rw [logeq]; dsimp only [x]; field_simp; linarith only [mean]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨a,t,h⟩; obtain ⟨⟨l,r⟩,_,val⟩ := read a t h
    rw [←val,←left,←right]; exact ⟨dec ⟨l.le,r.le⟩ ⟨endgt.le,le_rfl⟩ r,
      dec ⟨le_rfl,endgt.le⟩ ⟨l.le,r.le⟩ l⟩
  · rintro ⟨lo,hi⟩; obtain ⟨x,mem,eq⟩ := intermediate_value_Icc' endgt.le cf
      (show m/b∈Icc (F (1/s)) (F 1) by rw [right,left]; exact ⟨lo.le,hi.le⟩)
    have l : 1<x := lt_of_le_of_ne mem.1 (by rintro rfl; linarith only [hi,eq,left])
    have r : x<1/s := lt_of_le_of_ne mem.2 (by rintro e; rw [e,right] at eq; linarith only [eq,lo])
    have px : 0<x := by linarith only [l]
    have sx := mul_pos ps px
    refine ⟨b*(x-1),b*log (s*x),mul_pos pb (sub_pos.mpr l),?_,?_,?_⟩
    · apply mul_neg_of_pos_of_neg pb; apply log_neg sx
      have e := (lt_div_iff₀ ps).mp r; linarith only [e]
    · rw [mul_div_cancel_left₀ _ pb.ne',exp_log sx]; field_simp; ring
    · have e := (eq_div_iff pb.ne').mp eq; dsimp only [F] at e; linarith only [e]
  · intro a t A T h H; obtain ⟨l,et,em⟩ := read a t h; obtain ⟨r,eT,eM⟩ := read A T H
    have eq := dec.injOn ⟨l.1.le,l.2.le⟩ ⟨r.1.le,r.2.le⟩ (em.trans eM.symm)
    exact ⟨by field_simp at eq; linarith only [eq],by rw [et,eT,eq]⟩
  · intro a t h x; obtain ⟨l,_,em⟩ := read a t h; change F x=_ at em
    have lx : 1<x := l.1; have px : 0<x := by linarith only [lx]
    rw [←em]; dsimp only [F]; rw [log_mul ps.ne' px.ne']
    have sq := sq_sqrt px.le; have lo := log_le_sub_one_of_pos (sqrt_pos.mpr px)
    rw [log_sqrt px.le] at lo; have hi := log_le_sub_one_of_pos (inv_pos.mpr px); rw [log_inv] at hi
    refine ⟨by nlinarith only [lo,sq],?_⟩
    apply (le_div_iff₀ px).mpr; field_simp at hi; linarith only [hi]

end MathlibExt.Probability
