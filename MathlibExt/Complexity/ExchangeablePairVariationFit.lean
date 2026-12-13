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

/-- **An optimal independent approximation in variation matches a dominant diagonal atom.**
An exchangeable binary table has diagonal masses $a^2,b^2$, with $a\ge b>0$ and
positive off-diagonal masses. Assume $a+b>1$, the positive-association regime.
Among all independent binary pairs, even those with different success probabilities,
the least total variation is $b^2-(1-a)^2$. The optimal success probabilities must
both be $a$, except that when $a=b$ the two probabilities may instead both be $1-b$.
Total variation is written here as the sum of the positive cell deficits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, asks for the density formula for total
variation on the cube. The independent approximation of an overdispersed binary pair is proved
here. -/
theorem exchangeable_pair_variation_fit (a b : ℝ) (bpos : 0 < b) (dom : b ≤ a)
    (inside : a ^ 2 + b ^ 2 < 1) (excess : 1 < a + b) :
    let c := (1-a^2-b^2)/2
    let loss := fun x y : ℝ => max 0 (a^2-x*y)+max 0 (b^2-(1-x)*(1-y))+
      max 0 (c-x*(1-y))+max 0 (c-(1-x)*y)
    let best := b^2-(1-a)^2
    loss a a=best ∧ ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,best≤loss x y ∧
      (loss x y=best ↔ x=y ∧ (x=a ∨ (a=b ∧ x=1-b))) := by
  intro c loss best; have ap := bpos.trans_le dom
  have aa : a<1 := by nlinarith only [sq_nonneg (a-1),sq_nonneg b,inside]
  have bb := dom.trans_lt aa
  have strict : 0<best := by
    have h := mul_pos (show 0<b-(1-a) by linarith only [excess])
      (show 0<b+(1-a) by linarith only [bpos,aa])
    dsimp only [best]; nlinarith only [h]
  have atA : loss a a=best := by
    dsimp only [loss,c,best]; rw [show a^2-a*a=0 by ring,max_self]
    have off : (1-a^2-b^2)/2-a*(1-a)≤0 := by dsimp only [best] at strict; nlinarith only [strict]
    rw [max_eq_right (by dsimp only [best] at strict; nlinarith only [strict]),max_eq_left off,
      mul_comm (1-a) a,max_eq_left off]; ring
  have atB (same : a=b) : loss (1-b) (1-b)=best := by
    subst b; convert atA using 1; dsimp only [loss]; simp only [sub_sub_cancel]; ring_nf
  refine ⟨atA,?_⟩; intro x X y Y
  let t := (x+y)/2; let d := (x-y)/2
  let A := a^2-x*y; let B := b^2-(1-x)*(1-y)
  have xa : A=a^2-t^2+d^2 := by dsimp [A,t,d]; ring
  have xb : B=b^2-(1-t)^2+d^2 := by dsimp [B,t,d]; ring
  have lo : 0≤t := by dsimp [t]; linarith only [X.1,Y.1]
  have hi : t≤1 := by dsimp [t]; linarith only [X.2,Y.2]
  have bounds : A≤loss x y ∧ B≤loss x y ∧ A+B≤loss x y := by
    dsimp only [loss]; have m := le_max_right (0:ℝ) A; have n := le_max_right (0:ℝ) B
    have l := le_max_left (0:ℝ) A; have r := le_max_left (0:ℝ) B
    have g := le_max_left (0:ℝ) (c-x*(1-y)); have h := le_max_left (0:ℝ) (c-(1-x)*y)
    change _≤max 0 A+max 0 B+_+_ ∧ _≤max 0 A+max 0 B+_+_ ∧ _≤max 0 A+max 0 B+_+_
    exact ⟨by linarith,by linarith,by linarith⟩
  have eqv : a^2-(1-b)^2=best+2*(a-b)*(a+b-1) := by dsimp [best]; ring
  have positive := mul_nonneg (sub_nonneg.mpr dom) (sub_nonneg.mpr excess.le)
  have sharp : best+d^2≤loss x y ∧ (loss x y=best → t=a ∨ (a=b ∧ t=1-b)) := by
    rcases le_or_gt t (1-b) with l|l
    · have f := mul_nonneg (sub_nonneg.mpr l) (show 0≤1-b+t by linarith only [bb,lo])
      refine ⟨by nlinarith only [f,eqv,positive,xa,bounds.1],?_⟩; intro eq; right
      have eql : a=b := by
        by_contra! ne; have apb := lt_of_le_of_ne dom (Ne.symm ne)
        nlinarith only [f,eqv,xa,bounds.1,eq,sq_nonneg d,
          mul_pos (sub_pos.mpr apb) (sub_pos.mpr excess)]
      refine ⟨eql,?_⟩; by_contra! ne; have sl := lt_of_le_of_ne l ne
      nlinarith only [eqv,positive,xa,bounds.1,eq,sq_nonneg d,
        mul_pos (sub_pos.mpr sl) (show 0<1-b+t by linarith only [bb,lo])]
    · rcases le_or_gt a t with r|r
      · have gap := mul_nonneg (sub_nonneg.mpr r) (show 0≤2-t-a by linarith only [hi,aa])
        refine ⟨by dsimp only [best]; nlinarith only [gap,xb,bounds.2.1],?_⟩; intro eq; left
        by_contra! ne; have sr := lt_of_le_of_ne r ne.symm
        dsimp only [best] at eq; nlinarith only [eq,xb,bounds.2.1,sq_nonneg d,
          mul_pos (sub_pos.mpr sr) (show 0<2-t-a by linarith only [hi,aa])]
      · have gap := mul_pos (sub_pos.mpr r) (show 0<t+a-1 by linarith only [dom,l])
        have large : best+d^2<loss x y := by
          dsimp only [best]; nlinarith only [gap,xa,xb,bounds.2.2,sq_nonneg d]
        exact ⟨large.le,fun eq => by linarith only [eq,large,sq_nonneg d]⟩
  refine ⟨by linarith only [sharp.1,sq_nonneg d],⟨?_,?_⟩⟩
  · intro eq; have negative : d^2≤0 := by linarith only [sharp.1,eq]
    have zero : d=0 := sq_eq_zero_iff.mp (le_antisymm negative (sq_nonneg d))
    have same : x=y := by dsimp only [d] at zero; linarith only [zero]
    have xt : x=t := by dsimp only [t]; linarith only [same]
    exact ⟨same,xt ▸ sharp.2 eq⟩
  · rintro ⟨rfl,h⟩; rcases h with ha|⟨same,hb⟩
    · rw [ha]; exact atA
    · rw [hb]; exact atB same

end MathlibExt.Probability
