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

/-- **Four ordered bit probabilities have one ambiguous hidden-pair count law.**
With four calibrated probabilities $a<b<c<d$, select one of two disjoint pairs and
count its independent successes. The law is encoded by the mean and the probability
of two successes. Mixing $ab$ with $cd$ cannot give the law of either other pairing.
Mixing $ac$ with $bd$ can agree with a mixture of $ad$ and $bc$, but at exactly one
pair of interior weights. Here each mixing weight multiplies the first named pair.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. The unique ambiguous count law among hidden pairings of four ordered success
probabilities is proved here. -/
theorem four_calibrated_pair_mixtures (a b c d : ℝ) (ab : a < b) (bc : b < c) (cd : c < d) :
    let P := fun a b : ℝ => (a+b,a*b)
    let mix := fun (p q : ℝ × ℝ) (t : ℝ) => (t*p.1+(1-t)*q.1,t*p.2+(1-t)*q.2)
    let S := mix (P a b) (P c d); let X := mix (P a c) (P b d); let N := mix (P a d) (P b c)
    let r := (c-b)/(d-a+(c-b)); let u := ((b+d)-(N r).1)/(b+d-(a+c))
    r∈Set.Ioo (0:ℝ) 1 ∧ u∈Set.Ioo (0:ℝ) 1 ∧
      (∀ s,∀ t∈Set.Icc (0:ℝ) 1,S s≠X t ∧ S s≠N t) ∧
      ∀ s t : ℝ,X s=N t ↔ s=u ∧ t=r := by
  intro P mix S X N r u
  let side := fun (p q z : ℝ × ℝ) => (q.1-p.1)*(z.2-p.2)-(q.2-p.2)*(z.1-p.1)
  have aff p q z w t : side p q (mix z w t)=t*side p q z+(1-t)*side p q w := by
    dsimp only [mix,side]; ring
  have line p q t : side p q (mix p q t)=0 := by dsimp only [side,mix]; ring
  let H := side (P a b) (P c d); let J := side (P a c) (P b d)
  have f1 : H (P a c)= -(d-a)*(c-a)*(c-b) := by dsimp only [H,side,P]; ring
  have f2 : H (P b d)= -(d-b)*(d-a)*(c-b) := by dsimp only [H,side,P]; ring
  have f3 : H (P a d)= -(d-a)*(d-b)*(c-a) := by dsimp only [H,side,P]; ring
  have f4 : H (P b c)= -(c-a)*(c-b)*(d-b) := by dsimp only [H,side,P]; ring
  have ac := ab.trans bc; have bd := bc.trans cd; have ad := ac.trans cd
  have blend x y (hx : x<0) (hy : y<0) t (ht : t∈Set.Icc (0:ℝ) 1) : t*x+(1-t)*y<0 := by
    by_cases z : t=0; · rw [z]; linarith only [hy]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht.1 (Ne.symm z)) hx)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hy.le)
  have fX t (h : t∈Set.Icc (0:ℝ) 1) : H (X t)<0 := by
    change side _ _ (mix _ _ t)<0; rw [aff]
    change t*H (P a c)+(1-t)*H (P b d)<0; rw [f1,f2]; apply blend _ _ _ _ t h
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ad)) (sub_pos.mpr ac)) (sub_pos.mpr bc)
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr bd)) (sub_pos.mpr ad)) (sub_pos.mpr bc)
  have fN t (h : t∈Set.Icc (0:ℝ) 1) : H (N t)<0 := by
    change side _ _ (mix _ _ t)<0; rw [aff]
    change t*H (P a d)+(1-t)*H (P b c)<0; rw [f3,f4]; apply blend _ _ _ _ t h
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ad)) (sub_pos.mpr bd)) (sub_pos.mpr ac)
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ac)) (sub_pos.mpr bc)) (sub_pos.mpr bd)
  have jn t : J (N t)=(b-a)*(d-c)*((c-b)-t*(d-a+c-b)) := by dsimp only [J,N,P,mix,side]; ring
  have den : 0<d-a+(c-b) := by linarith only [ad,bc]
  have dx : 0<b+d-(a+c) := by linarith only [ab,cd]
  have root t : J (N t)=0 ↔ t=r := by
    rw [jn,mul_eq_zero,or_iff_right (mul_pos (sub_pos.mpr ab) (sub_pos.mpr cd)).ne']
    dsimp only [r]; rw [eq_div_iff den.ne']; constructor <;> intro e <;> linarith only [e]
  have pr : 0<r := div_pos (sub_pos.mpr bc) den
  have sr : r<1 := (div_lt_one den).mpr (by linarith only [ad])
  have lo : a+c<(N r).1 := by
    dsimp only [N,mix,P]
    nlinarith only [mul_pos pr (sub_pos.mpr cd),mul_pos (sub_pos.mpr sr) (sub_pos.mpr ab)]
  have high : (N r).1<b+d := by
    dsimp only [N,mix,P]
    nlinarith only [mul_pos pr (sub_pos.mpr ab),mul_pos (sub_pos.mpr sr) (sub_pos.mpr cd)]
  refine ⟨⟨pr,sr⟩,⟨div_pos (sub_pos.mpr high) dx,(div_lt_one dx).mpr (by linarith only [lo])⟩,?_,?_⟩
  · intro s t ht; have z : H (S s)=0 := line _ _ _
    exact ⟨fun eq => (fX t ht).ne (eq ▸ z),fun eq => (fN t ht).ne (eq ▸ z)⟩
  · intro s t; constructor
    · intro e; have rt := (root t).mp (e ▸ line (P a c) (P b d) s)
      have q := congrArg Prod.fst e; rw [rt] at q
      refine ⟨(eq_div_iff dx.ne').mpr ?_,rt⟩; dsimp only [X,mix,P] at q; linarith only [q]
    · rintro ⟨rfl,rfl⟩; have first : (X u).1=(N r).1 := by
        dsimp only [X,u,mix,P]; field_simp [dx.ne']; ring
      have p := line (P a c) (P b d) u; have q := (root r).mpr rfl
      apply Prod.ext first; apply mul_left_cancel₀ dx.ne'
      change side (P a c) (P b d) (X u)=0 at p; dsimp only [J] at q
      dsimp only [side,P] at p q; rw [first] at p; linear_combination p-q

end MathlibExt.Probability
