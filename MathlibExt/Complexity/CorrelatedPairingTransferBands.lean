/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Two correlated pairings share a four-bit count law on a clipped mass-transfer curve.**
Four labeled Bernoulli bits have known positive success probabilities $a<b<c<d<1$. The two
pairs are independent; within each pair the joint success mass is strictly above the
independent product and may reach the smaller marginal. Compare pairings $(a,c),(b,d)$
and $(a,d),(b,c)$. All four bits are counted together, without reporting successes by pair.
The two count laws agree exactly for joint success masses obtained by adding $t$ to the
two low probabilities and subtracting $t$ from the two high ones before multiplying each
pair. The transfer is unique for a specified pair of models. Feasible transfers are exactly
$0<t<c-b$ with $(a+t)(d-t)\le a$; this upper cap can exclude an entire middle interval.
For $(1/4,4/15,4/5,5/6)$ the feasible set is $(0,1/12]\cup[1/2,8/15)$. The polynomial
readings are the quadratic, cubic and quartic coefficients of the count generating function
expanded at one; its constant and linear coefficients are already fixed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent product sampling. The
simultaneous pair-transfer classification is derived here. -/
theorem correlated_pairing_transfer_bands (a b c d : ℝ)
    (order : 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 1) :
    let read := fun s t u v : ℝ => (u+v+s*t,t*u+s*v,u*v)
    let law := fun x y u : ℝ => x*y<u ∧ u≤x
    let valid := fun u v U V => law a c u ∧ law b d v ∧ law a d U ∧ law b c V
    let shift := fun (t : ℝ) (x y : ℝ) => (x+t)*(y-t)
    (∀ u v U V,read (a+c) (b+d) u v=read (a+d) (b+c) U V ↔
      ∃! t : ℝ,u=shift t a c ∧ v=shift t b d ∧ U=shift t a d ∧ V=shift t b c) ∧
      (∀ t,valid (shift t a c) (shift t b d) (shift t a d) (shift t b c) ↔
        0<t ∧ t<c-b ∧ (a+t)*(d-t)≤a) ∧
      ∀ t : ℝ,(0<t ∧ t<4/5-4/15 ∧ (1/4+t)*(5/6-t)≤1/4) ↔
        t∈Ioc (0:ℝ) (1/12) ∨ t∈Ico (1/2:ℝ) (8/15) := by
  intro read law valid shift; obtain ⟨pa,ab,bc,cd,d1⟩ := order
  have h := (sub_pos.mpr cd).ne'
  constructor
  · intro u v U V; constructor
    · intro e; dsimp only [read] at e; simp only [Prod.mk.injEq] at e; obtain ⟨p,q,r⟩ := e
      let t := (U-u)/(d-c)-a
      have u0 : U-u=(a+t)*(d-c) := by dsimp only [t]; field_simp [h]; ring
      have v0 : v-V=(b+t)*(d-c) := by linear_combination u0+p
      have s : u-v=(a+t)*(b+c)-(b+t)*(a+d) := by
        apply mul_right_cancel₀ h; linear_combination q+(b+c)*u0-(a+d)*v0
      have prod : (a+t)*v-(b+t)*U=0 := by
        apply mul_right_cancel₀ h; linear_combination -r-v*u0+U*v0
      have u1 : u=(a+t)*(c-t) := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr ab.ne)
        linear_combination prod+(a+t)*s+(b+t)*u0
      have v1 : v=(b+t)*(d-t) := by linear_combination u1-s
      have U1 : U=(a+t)*(d-t) := by linear_combination u1+u0
      have V1 : V=(b+t)*(c-t) := by linear_combination v1-v0
      refine ⟨t,⟨u1,v1,U1,V1⟩,?_⟩
      rintro z ⟨uz,_,Uz,_⟩; dsimp only [shift] at uz Uz
      apply mul_right_cancel₀ h; linear_combination u0+uz-Uz
    · rintro ⟨t,⟨rfl,rfl,rfl,rfl⟩,_⟩; dsimp only [read,shift]; congr 1 <;> ring_nf
  constructor
  · intro t; constructor
    · rintro ⟨_,_,U,V⟩; change b*c<(b+t)*(c-t) ∧ _ at V
      have positive : 0<t := by
        by_contra! z
        have p := mul_nonpos_of_nonpos_of_nonneg z (show 0≤c-b-t by linarith only [bc,z])
        nlinarith only [p,V.1]
      have cap : t<c-b := by
        by_contra! z
        have l : c-b-t≤0 := by linarith only [z]
        nlinarith only [V.1,mul_nonpos_of_nonneg_of_nonpos positive.le l]
      exact ⟨positive,cap,U.2⟩
    · rintro ⟨pos,cap,upper⟩; have dd : d-t<1 := by linarith only [d1,pos]
      have low : ∀ x y : ℝ,y-x>t → x*y<(x+t)*(y-t) := by
        intro x y h; nlinarith only [mul_pos pos (sub_pos.mpr h)]
      have vb : (b+t)*(d-t)≤b := by nlinarith only [upper,mul_pos (sub_pos.mpr ab) (sub_pos.mpr dd)]
      have ac : (a+t)*(c-t)≤a := by nlinarith only [upper,mul_pos (add_pos pa pos) (sub_pos.mpr cd)]
      have cb : (b+t)*(c-t)≤b := by
        nlinarith only [vb,mul_pos (add_pos (pa.trans ab) pos) (sub_pos.mpr cd)]
      exact ⟨⟨low _ _ (by linarith only [cap,ab]),ac⟩,⟨low _ _ (by linarith only [cap,cd]),vb⟩,
        ⟨low _ _ (by linarith only [cap,ab,cd]),upper⟩,low _ _ cap,cb⟩
  · intro t; have e : 1/4-(1/4+t)*(5/6-t)=(t-1/12)*(t-1/2) := by ring
    constructor
    · rintro ⟨lo,hi,h⟩; by_cases z : t≤1/12
      · exact Or.inl ⟨lo,z⟩
      · refine Or.inr ⟨?_,by linarith only [hi]⟩; by_contra! m
        nlinarith only [e,h,mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge z)) (sub_neg.mpr m)]
    · rintro (⟨lo,hi⟩|⟨lo,hi⟩)
      · have prod := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi)
          (show t-1/2≤0 by linarith only [hi])
        exact ⟨lo,by linarith only [hi],by linarith only [e,prod]⟩
      · have prod := mul_nonneg (show 0≤t-1/12 by linarith only [lo]) (sub_nonneg.mpr lo)
        exact ⟨by linarith only [lo],by linarith only [hi],by linarith only [e,prod]⟩

end MathlibExt.Probability
