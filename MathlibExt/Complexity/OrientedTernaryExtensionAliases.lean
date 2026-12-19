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

/-- **Two incompatible middle masses can fit every reading of a direction-blind triple survey.**
Select one of two directions secretly with strictly interior probabilities, draw three ternary
letters independently from a strictly positive law and retain only a strict run in that
direction. Orient the unequal endpoint letter probabilities in increasing order. Conditional on
retention, let $m,v$ be the chances that the next one or two letters respectively repeat its
last letter. For $0<m$, $m^2<v<m$, the run probability has a sharp positive cap. Each positive
value below it permits exactly two sums of endpoint probabilities and hence two middle masses.
They coalesce at the cap. One further repetition separates those sums with slope $v-m^2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent draws from a finite
alphabet with positive masses. The inverse for ordered streaks selected in a hidden direction is
proved here. -/
theorem oriented_ternary_extension_aliases (m v : ℝ) (pm : 0 < m) (mv : m ^ 2 < v)
    (vm : v < m) :
    let fit := fun a b c w : ℝ => 0<a ∧ 0<b ∧ a<c ∧ w∈Ioo (0:ℝ) 1 ∧ a+b+c=1 ∧
      w*a+(1-w)*c=m ∧ w*a^2+(1-w)*c^2=v
    let cap := (m-v)^2/(4*m)
    let S := fun q : ℝ => {u : ℝ | ∃ a b c w,fit a b c w ∧ a*b*c=q ∧ a+c=u}
    (∀ q : ℝ,0<q → ((S q).Nonempty ↔ q∈Ioc (0:ℝ) cap)) ∧
      (∀ q∈Ioc (0:ℝ) cap,S q={u : ℝ | |2*m*u-(m+v)|=sqrt ((m-v)^2-4*m*q)}) ∧
        ∀ a b c w A B C W,fit a b c w → fit A B C W →
          a*b*c=A*B*C → (w*a^3+(1-w)*c^3)-(W*A^3+(1-W)*C^3)=(a+c-A-C)*(v-m^2) := by
  intro fit cap S; let F := fun u : ℝ => (1-u)*(m*u-v)
  have solve u : (∃ a b c w,fit a b c w ∧ a+c=u) ↔ u∈Ioo (v/m) 1 := by
    constructor
    · rintro ⟨a,b,c,w,⟨pa,pb,ac,_,sum,one,two⟩,rfl⟩
      have prod : m*(a+c)-v=a*c := by linear_combination two-(a+c)*one
      exact ⟨(div_lt_iff₀ pm).mpr (by nlinarith only [prod,mul_pos pa (pa.trans ac)]),
        by linarith only [pb,sum]⟩
    · intro h; let d := sqrt ((u-2*m)^2+4*(v-m^2))
      have sq : d^2=(u-2*m)^2+4*(v-m^2) := sq_sqrt (by positivity)
      have pd : 0<d := sqrt_pos.mpr (by positivity)
      have gap : |u-2*m|<d := (sq_lt_sq₀ (abs_nonneg _) pd.le).mp (by rw [sq_abs]; linarith only
        [sq,mv])
      let a := (u-d)/2; let c := (u+d)/2
      have below : a<m := by dsimp only [a]; linarith only [le_abs_self (u-2*m),gap]
      have above : m<c := by dsimp only [c]; linarith only [neg_le_abs (u-2*m),gap]
      have prod : a*c=m*u-v := by dsimp only [a,c]; nlinarith only [sq]
      have pr : 0<m*u-v := by linarith only [(div_lt_iff₀ pm).mp h.1]
      have pa : 0<a := pos_of_mul_pos_left (prod ▸ pr) (pm.trans above).le
      let w := (c-m)/(c-a); have ac := below.trans above; have da := sub_pos.mpr ac
      have sel : w*(c-a)=c-m := div_mul_cancel₀ _ da.ne'
      have sum : a+c=u := by dsimp only [a,c]; ring
      have hw : w<1 := (div_lt_one da).mpr (by linarith only [below])
      have norm : a+(1-u)+c=1 := by linarith only [sum]
      have first : w*a+(1-w)*c=m := by linarith only [sel]
      refine ⟨a,1-u,c,w,⟨pa,sub_pos.mpr h.2,ac,⟨div_pos (sub_pos.mpr above) da,hw⟩,
        norm,first,?_⟩,sum⟩
      linear_combination -(c+a)*sel-prod+m*sum
  have facts a b c w (h : fit a b c w) : a*c=m*(a+c)-v ∧ a*b*c=F
    (a+c) ∧ w*a^3+(1-w)*c^3=(a+c)*(v-m^2)+m*v := by
    obtain ⟨_,_,_,_,sum,one,two⟩ := h; have prod : a*c=m*(a+c)-v := by
      linear_combination (a+c)*one-two
    refine ⟨prod,?_,?_⟩
    · dsimp only [F]; linear_combination a*c*sum+(1-a-c)*prod
    · linear_combination (a+c)*two-a*c*one-m*prod
  have fits q u : u∈S q ↔ u∈Ioo (v/m) 1 ∧ F u=q := by
    constructor
    · rintro ⟨a,b,c,w,ok,p,rfl⟩
      exact ⟨(solve _).mp ⟨_,_,_,_,ok,rfl⟩,(facts _ _ _ _ ok).2.1.symm.trans p⟩
    · rintro ⟨h,e⟩; obtain ⟨a,b,c,w,ok,rfl⟩ := (solve _).mpr h
      exact ⟨_,_,_,_,ok,(facts _ _ _ _ ok).2.1.trans e,rfl⟩
  have square u : (2*m*u-(m+v))^2=(m-v)^2-4*m*F u := by dsimp only [F]; ring
  have exactSet q (pq : 0<q) (bound : q≤cap) u : u∈S q ↔ |2*m*u-(m+v)|=sqrt ((m-v)^2-4*m*q) := by
    have disc : 0≤(m-v)^2-4*m*q := by nlinarith only [(le_div_iff₀ (by positivity)).mp bound]
    have root := sq_sqrt disc; have small : sqrt ((m-v)^2-4*m*q)<m-v :=
      (sq_lt_sq₀ (sqrt_nonneg _) (sub_pos.mpr vm).le).mp (by nlinarith only [root,mul_pos pm pq])
    rw [fits]; constructor
    · rintro ⟨_,eq⟩; have v := square u; rw [eq] at v
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (v.trans root.symm) with t|t <;>
        simp only [t,abs_neg,abs_of_nonneg (sqrt_nonneg _)]
    · intro e; have h := abs_lt.mp (e.trans_lt small); have t := congrArg (·^2) e
      rw [sq_abs, root] at t
      refine ⟨⟨(div_lt_iff₀ pm).mpr (by linarith only [h.1]),?_⟩,?_⟩
      · by_contra! no; nlinarith only [h.2,mul_le_mul_of_nonneg_left no pm.le]
      · exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<4) pm).ne'
          (show 4*m*F u=4*m*q by linarith only [t,square u])
  refine ⟨?_,fun q h => Set.ext (exactSet q h.1 h.2),?_⟩
  · intro q pq; constructor
    · rintro ⟨u,ok⟩; have h := square u; rw [(fits _ _).mp ok |>.2] at h
      exact ⟨pq,(le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg (2*m*u-(m+v)),h])⟩
    · intro h; let d := sqrt ((m-v)^2-4*m*q)
      refine ⟨(m+v+d)/(2*m),(exactSet _ pq h.2 _).mpr ?_⟩
      rw [mul_div_cancel₀ _ (by positivity : 2*m≠0)]; dsimp only [d]
      rw [add_sub_cancel_left, abs_of_nonneg (sqrt_nonneg _)]
  · intro a b c w A B C W ok OK _; linear_combination (facts _ _ _ _ ok).2.2-(facts _ _ _ _ OK).2.2

end MathlibExt.Probability
