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

/-- **Unnamed absolute-loss scores leave one or two possible shapes on five sites.**
Five ordered sites have equal weight. Center at the median and orient the nearer inner
neighbor to its left. Write $m$ for five times the loss at the median and $s<t<u<v$ for
the four sorted excess losses, also multiplied by five. Pair a lower and an upper excess
on each side. If the two lower excesses are $s,t$ there are exactly two fits; if they
are $s,u$ there is just one. The median score decides between those cases, and the
formulas give all four gaps of each fit. Only these distinct-excess readings are covered.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Figure 11.1, p. 353, illustrates the absolute-value test for real sums.
The ambiguity of an unordered absolute-loss profile on five ordered sites is proved here. -/
theorem five_site_unnamed_loss (a b c d m s t u v : ℝ) (pa : 0 < a) (pb : 0 < b)
    (bc : b < c) (pd : 0 < d) (tu : t < u) (uv : u < v) :
    let L := fun x : ℝ => |x-(-a-b)|+|x-(-b)|+|x|+|x-c|+|x-(c+d)|
    let sort := fun x X y Y : ℝ => if X<y then (x,X,y,Y) else (x,y,min X Y,max X Y)
    (L 0=m ∧ sort (L (-b)-m) (L (-a-b)-m) (L c-m) (L (c+d)-m)=(s,t,u,v)) ↔
      (3*m=(s+t+u+v)+4*(s+t) ∧ b=s ∧ c=t ∧
        ((3*a=u-s ∧ 3*d=v-t) ∨ (3*a=v-s ∧ 3*d=u-t))) ∨
      (3*m=(s+t+u+v)+4*(s+u) ∧ b=s ∧ c=u ∧ 3*a=t-s ∧ 3*d=v-u) := by
  intro L sort
  have val0 : L 0=a+2*b+2*c+d := by
    dsimp only [L]
    rw [abs_of_nonneg (by linarith : 0≤0-(-a-b)),
      abs_of_nonneg (by linarith : 0≤0-(-b)),
      abs_zero,
      abs_of_nonpos (by linarith : 0-c≤0),
      abs_of_nonpos (by linarith : 0-(c+d)≤0)]; ring
  have vb : L (-b)=L 0+b := by
    rw [val0]; dsimp only [L]
    rw [abs_of_nonneg (by linarith : 0≤(-b)-(-a-b)),
      abs_of_nonneg (by linarith : 0≤(-b)-(-b)),
      abs_of_nonpos (by linarith : (-b)≤0),
      abs_of_nonpos (by linarith : (-b)-c≤0),
      abs_of_nonpos (by linarith : (-b)-(c+d)≤0)]; ring
  have va : L (-a-b)=L 0+b+3*a := by
    rw [val0]; dsimp only [L]
    rw [abs_of_nonneg (by linarith : 0≤(-a-b)-(-a-b)),
      abs_of_nonpos (by linarith : (-a-b)-(-b)≤0),
      abs_of_nonpos (by linarith : (-a-b)≤0),
      abs_of_nonpos (by linarith : (-a-b)-c≤0),
      abs_of_nonpos (by linarith : (-a-b)-(c+d)≤0)]; ring
  have vc : L c=L 0+c := by
    rw [val0]; dsimp only [L]
    rw [abs_of_nonneg (by linarith : 0≤c-(-a-b)),
      abs_of_nonneg (by linarith : 0≤c-(-b)),
      abs_of_nonneg (by linarith : 0≤c),
      abs_of_nonneg (by linarith : 0≤c-c),
      abs_of_nonpos (by linarith : c-(c+d)≤0)]; ring
  have vd : L (c+d)=L 0+c+3*d := by
    rw [val0]; dsimp only [L]
    rw [abs_of_nonneg (by linarith : 0≤(c+d)-(-a-b)),
      abs_of_nonneg (by linarith : 0≤(c+d)-(-b)),
      abs_of_nonneg (by linarith : 0≤(c+d)),
      abs_of_nonneg (by linarith : 0≤(c+d)-c),
      abs_of_nonneg (by linarith : 0≤(c+d)-(c+d))]; ring
  rw [vb,va,vc,vd,val0]; dsimp only [sort]
  constructor
  · rintro ⟨eq,h⟩; rw [eq] at h; simp only [add_sub_cancel_left,show m+b+3*a-m=b+3*a by ring,
      show m+c+3*d-m=c+3*d by ring] at h
    split_ifs at h with r
    · simp only [Prod.mk.injEq] at h; obtain ⟨sB,e,uC,f⟩ := h
      right; refine ⟨?_,sB,uC,?_,?_⟩ <;> linarith only [eq,e,f,sB,uC]
    · rcases le_total (b+3*a) (c+3*d) with lo|hi
      · rw [min_eq_left lo,max_eq_right lo] at h; simp only [Prod.mk.injEq] at h
        obtain ⟨sB,tC,e,f⟩ := h; left
        refine ⟨?_,sB,tC,Or.inl ⟨?_,?_⟩⟩ <;> linarith only [eq,e,f,sB,tC]
      · rw [min_eq_right hi,max_eq_left hi] at h; simp only [Prod.mk.injEq] at h
        obtain ⟨sB,tC,e,f⟩ := h; left
        refine ⟨?_,sB,tC,Or.inr ⟨?_,?_⟩⟩ <;> linarith only [eq,e,f,sB,tC]
  · rintro (⟨eq,sB,tC,⟨e,f⟩|⟨e,f⟩⟩|⟨eq,sB,tC,e,f⟩) <;>
      have z : a+2*b+2*c+d=m := by linarith only [eq,e,f,sB,tC]
    all_goals refine ⟨z,?_⟩; rw [z]; simp only [add_sub_cancel_left,
      show m+b+3*a-m=b+3*a by ring,show m+c+3*d-m=c+3*d by ring]
    · have l : b+3*a=u := by linarith only [sB,e]
      have r : c+3*d=v := by linarith only [tC,f]
      rw [l,r,sB,tC,ite_eq_right tu.not_gt,min_eq_left uv.le,max_eq_right uv.le]
    · have l : b+3*a=v := by linarith only [sB,e]
      have r : c+3*d=u := by linarith only [tC,f]
      rw [l,r,sB,tC,ite_eq_right (tu.trans uv).not_gt,min_eq_right uv.le,max_eq_left uv.le]
    · have l : b+3*a=t := by linarith only [sB,e]
      have r : c+3*d=v := by linarith only [tC,f]
      rw [l,r,sB,tC,ite_eq_left tu]

end MathlibExt.Probability
