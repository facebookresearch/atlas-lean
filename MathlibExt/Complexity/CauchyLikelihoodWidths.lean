/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Widths of two Cauchy likelihood windows distinguish a point fit from a half-line.**
Two Cauchy densities have the same scale and locations separated by twice a positive
half-separation. Use coordinates relative to their midpoint. At two likelihood-ratio
thresholds $1<r<s$, observe only the squared half-width of each open winning interval,
recording zero for an empty window. A positive weak-threshold width fixes a line in
squared-parameter space. The strong reading selects either a point or a closed ray on
that line, subject to positive scale and separation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks for a density expression for total
variation on the cube. The unequal-prior likelihood-window calibration for equal-scale Cauchy
shifts is proved here. -/
theorem cauchy_likelihood_widths (r s : ℝ) (pr : 1 < r) (rs : r < s) :
    let C := fun z : ℝ => 4*z/(z-1)^2
    let W := fun z a b : ℝ => max 0 (C z*a^2-b^2)
    let R := fun a b x : ℝ => ((x+a)^2+b^2)/((x-a)^2+b^2)
    let center := fun z a : ℝ => a*(z+1)/(z-1)
    C s<C r ∧ (∀ t>1,∀ a>0,∀ b>0,∀ x,t<R a b x ↔ (x-center t a)^2<W t a b) ∧
      ∀ w>0,∀ z≥0,∀ a>0,∀ b>0,(W r a b=w ∧ W s a b=z) ↔
        b^2=C r*a^2-w ∧ ((0<z ∧ a^2=(w-z)/(C r-C s)) ∨ (z=0 ∧ w/(C r-C s)≤a^2)) := by
  intro C W R center
  have positive : 0<r*s-1 := by
    nlinarith only [mul_pos (sub_pos.mpr pr) (show 0<s by linarith only [pr,rs]),pr,rs]
  have key := mul_pos (sub_pos.mpr rs) positive
  have order : C s<C r := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))).mpr
    nlinarith only [key]
  have delta := sub_pos.mpr order
  refine ⟨order,?_,?_⟩
  · intro t ht a pa b pb x; have pos := sub_pos.mpr ht
    have den : 0<(x-a)^2+b^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos pb)
    dsimp only [R]; rw [lt_div_iff₀ den]
    change _ ↔ _<max 0 _; rw [lt_max_iff,or_iff_right (not_lt.mpr (sq_nonneg _))]
    have e : (C t*a^2-b^2-(x-center t a)^2)*(t-1)=((x+a)^2+b^2)-t*((x-a)^2+b^2) := by
      dsimp only [C,center]; field_simp [pos.ne']; ring
    rw [←sub_pos,←e,mul_pos_iff_of_pos_right pos,sub_pos]
  · intro w pw z nz a pa b pb; constructor
    · rintro ⟨l,h⟩; dsimp only [W] at l h
      have left : C r*a^2-b^2=w  := by
        rcases le_total 0 (C r*a^2-b^2) with L|R
        · simpa [max_eq_right L] using l
        · rw [max_eq_left R] at l; linarith only [l,pw]
      refine ⟨by linarith only [left],?_⟩; rcases eq_or_lt_of_le nz with e|p
      · right; refine ⟨e.symm,(div_le_iff₀ delta).mpr ?_⟩
        have v := le_max_right 0 (C s*a^2-b^2); rw [h,←e] at v; linarith only [v,left]
      · left; refine ⟨p,(eq_div_iff delta.ne').mpr ?_⟩
        rcases le_total 0 (C s*a^2-b^2) with L|R
        · rw [max_eq_right L] at h; linarith only [h,left]
        · rw [max_eq_left R] at h; linarith only [h,p]
    · rintro ⟨b2,⟨p,a2⟩|⟨rfl,a2⟩⟩ <;> dsimp only [W] <;> rw [b2]
      · have e := (eq_div_iff delta.ne').mp a2
        rw [show C r*a^2-(C r*a^2-w)=w by ring,show C s*a^2-(C r*a^2-w)=z by linarith only [e],
          max_eq_right pw.le,max_eq_right p.le]; exact ⟨rfl,rfl⟩
      · have e := (div_le_iff₀ delta).mp a2
        rw [show C r*a^2-(C r*a^2-w)=w by ring,max_eq_right pw.le,
          max_eq_left (show C s*a^2-(C r*a^2-w)≤0 by linarith only [e])]; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
