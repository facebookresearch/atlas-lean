/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Two signed disagreement increments put both a floor and a ceiling on the hidden offset.**
Round an interior cutoff and its offset version to bits, using the same uniform threshold with
strictly interior sharing probability and independent thresholds otherwise. Both shifts by the
unknown positive offset must be interior. For any $0<l<h$ with $l+h<1/2$, a prescribed mean and
half-difference of the two disagreement increments give exactly $(l,h)$ for the offset less the
mean increment. Each offset determines the cutoff and sharing probability. Baseline disagreement
increases strictly across this band and selects at most one fit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent draws from a finite
alphabet with positive masses. The disagreement inverse for threshold sharing and offsets is
proved here. -/
theorem rounding_sweep_offset_band (l h : ℝ) (pl : 0 < l) (lh : l < h)
    (room : l + h < 1 / 2) :
    let a := (1-2*(l+h))/2; let b := 2*l*h
    let D := fun x y r : ℝ => r*|x-y|+(1-r)*(x*(1-y)+y*(1-x))
    let fit := fun x d r : ℝ => 0<d ∧ d<x ∧ x+d<1 ∧ r∈Ioo (0:ℝ) 1 ∧
      D x (x+d) r-D x x r=a+b ∧ D x (x-d) r-D x x r=a-b
    let X := fun t : ℝ => (1-b/t)/2; let R := fun t : ℝ => a/(a+t)
    let base := fun t => (t^2-b^2)/(2*t*(t+a))
    (∀ d x r : ℝ,fit x d r ↔ d-a∈Ioo l h ∧ x=X (d-a) ∧ r=R (d-a)) ∧
      StrictMonoOn base (Icc l h) ∧ ∀ t∈Ioo l h, D (X t) (X t) (R t)=base t := by
  intro a b D fit X R base; have ph := pl.trans lh
  have pa : 0<a := by dsimp only [a]; linarith only [room]
  have pb : 0<b := by dsimp only [b]; positivity
  have shape t : 2*(a+t)*t-(t-b)=2*(t-l)*(t-h) := by dsimp only [a,b]; ring
  have inc x d r (pd : 0<d) : D x (x+d) r-D x x r=r*d+(1-r)*d*(1-2*x) ∧
      D x (x-d) r-D x x r=r*d-(1-r)*d*(1-2*x) := by
    dsimp only [D]
    rw [abs_of_nonpos (by linarith only [pd] : x-(x+d)≤0),abs_of_nonneg (by linarith only
      [pd] : 0≤x-(x-d)),sub_self,abs_zero]
    constructor <;> ring
  have fitted t (ht : t∈Ioo l h) : fit (X t) (a+t) (R t) := by
    have pt := pl.trans ht.1; have pp := add_pos pa pt
    have rx : R t*(a+t)=a := div_mul_cancel₀ _ pp.ne'
    have ex : (1-2*X t)*t=b := by dsimp only [X]; field_simp; ring
    have ok : a+t<X t := by
      have neg := mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) (sub_neg.mpr ht.2)
      by_contra! no; nlinarith only [shape t,ex,neg,mul_le_mul_of_nonneg_right no pt.le]
    have half : X t<1/2 := by dsimp only [X]; linarith only [div_pos pb pt]
    have both := inc (X t) (a+t) (R t) pp
    refine ⟨pp,ok,by linarith only [ok,half],⟨div_pos pa pp,(div_lt_one pp).mpr
      (by linarith only [pt])⟩,?_,?_⟩
    · rw [both.1]; linear_combination ex+(2*X t)*rx
    · rw [both.2]; linear_combination -ex+(2-2*X t)*rx
  constructor
  · intro d x r; constructor
    · rintro ⟨pd,dx,_,rr,one,two⟩; obtain ⟨f,g⟩ := inc x d r pd; rw [f] at one; rw [g] at two
      have sh : r*d=a := by linarith only [one,two]
      have tpos : 0<d-a := by nlinarith only [sh,mul_pos (sub_pos.mpr rr.2) pd]
      have val : (1-2*x)*(d-a)=b := by linear_combination (one-two)/2+(1-2*x)*sh
      have neg : (d-a-l)*(d-a-h)<0 := by
        nlinarith only [shape (d-a),val,mul_lt_mul_of_pos_right dx tpos]
      rcases mul_neg_iff.mp neg with bad|good
      · refine ⟨⟨by linarith only [bad.1],by linarith only [bad.2]⟩,?_,?_⟩
        · dsimp only [X]; field_simp [tpos.ne']; linarith only [val]
        · dsimp only [R]; rw [show a+(d-a)=d by ring]; exact (eq_div_iff pd.ne').mpr sh
      · exfalso; linarith only [good.1,good.2,lh]
    · rintro ⟨ht,rfl,rfl⟩; simpa only [show a+(d-a)=d by ring] using fitted _ ht
  · constructor
    · intro x hx y hy xy
      have xp := pl.trans_le hx.1; have yp := pl.trans_le hy.1
      have plus : 0<a*x*y+b^2*(x+y+a) := by positivity
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_pos (sub_pos.mpr xy) plus]
    · intro t ht; have pt := pl.trans ht.1; have d := add_pos pa pt
      dsimp only [D,X,R,base]; rw [sub_self,abs_zero]
      field_simp [pt.ne',d.ne',(add_pos pt pa).ne']; ring

end MathlibExt.Probability
