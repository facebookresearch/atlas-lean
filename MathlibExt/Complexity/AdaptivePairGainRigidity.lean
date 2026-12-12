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

/-- **Doubling the best fixed-pair reveal gain forces a selector on the first bit.**
For three independent fair signs let $a,b,c$ be singleton coefficients and $d,e,f$
the pair coefficients in order $12,13,23$. Read coordinate one and use its sign to
choose the better remaining coordinate. Gain means variance of the conditional mean.
When $b,c$ are nonzero, the optimized gain reaches twice the best fixed pair only for
equal-strength signals on opposite branches, with no first-coordinate main effect or
interaction between coordinates two and three. A cubic term would not be seen.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.15, p. 37, asks for the mean of a restricted cube score in
terms of its Walsh coefficients. The sharp two-reveal gain and its equality cases are proved
here. -/
theorem adaptive_pair_gain_rigidity (a b c d e f : ℝ) (nb : b ≠ 0) (nc : c ≠ 0) :
    let X := a^2+b^2+d^2; let Y := a^2+c^2+e^2; let Z := b^2+c^2+f^2
    let M := max X (max Y Z)
    let A := a^2+(max ((b+d)^2) ((c+e)^2)+max ((b-d)^2) ((c-e)^2))/2
    A≤2*M ∧ (A=2*M ↔ a=0 ∧ f=0 ∧ b^2=c^2 ∧ ((d=b ∧ e= -c) ∨ (d= -b ∧ e=c))) := by
  intro X Y Z M A
  have x : X≤M := le_max_left ..; have y : Y≤M := (le_max_left Y Z).trans (le_max_right ..)
  have z : Z≤M := (le_max_right Y Z).trans (le_max_right ..)
  let l := min ((b+d)^2) ((c+e)^2); let r := min ((b-d)^2) ((c-e)^2)
  have pl : 0≤l := le_min (sq_nonneg _) (sq_nonneg _)
  have pr : 0≤r := le_min (sq_nonneg _) (sq_nonneg _)
  have id : A+a^2+(l+r)/2=X+Y := by
    have first := min_add_max ((b+d)^2) ((c+e)^2); have second := min_add_max ((b-d)^2) ((c-e)^2)
    dsimp only [A,l,r,X,Y]; linear_combination (first+second)/2
  refine ⟨by linarith only [x,y,id,pl,pr,sq_nonneg a],⟨?_,?_⟩⟩
  · intro eq; have aa : a=0 := by nlinarith only [x,y,id,eq,pl,pr,sq_nonneg a]
    have L : l=0 := by linarith only [x,y,id,eq,pl,pr,sq_nonneg a]
    have R : r=0 := by linarith only [x,y,id,eq,pl,pr,sq_nonneg a]
    have bs : X=Y := by linarith only [x,y,id,eq,pl,pr,sq_nonneg a]
    have cap : Z≤X := by linarith only [x,y,z,id,eq,pl,pr,sq_nonneg a]
    have split {x y : ℝ} (t : min (x^2) (y^2)=0) : x=0 ∨ y=0 := by
      rcases le_total (x^2) (y^2) with h|h
      · rw [min_eq_left h] at t; exact Or.inl (sq_eq_zero_iff.mp t)
      · rw [min_eq_right h] at t; exact Or.inr (sq_eq_zero_iff.mp t)
    have signs : (d=b ∧ e= -c) ∨ (d= -b ∧ e=c) := by
      rcases split L with p|q <;> rcases split R with s|t
      · exfalso; apply nb; linarith only [p,s]
      · right; exact ⟨by linarith only [p],by linarith only [t]⟩
      · left; exact ⟨by linarith only [s],by linarith only [q]⟩
      · exfalso; apply nc; linarith only [q,t]
    refine ⟨aa,?_,?_,signs⟩ <;> dsimp only [X,Y,Z] at cap bs <;>
      rcases signs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [aa] at cap bs <;>
      nlinarith only [cap,bs,sq_nonneg f]
  · rintro ⟨az,fz,bc,signs⟩; subst a; subst f
    have x : X=2*c^2 := by dsimp only [X]; rcases signs with ⟨rfl,_⟩|⟨rfl,_⟩ <;> nlinarith only [bc]
    have y : Y=2*c^2 := by dsimp only [Y]; rcases signs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> ring
    have z : Z=2*c^2 := by dsimp only [Z]; nlinarith only [bc]
    have gain : M=2*c^2 := by rw [show M=max X (max Y Z) from rfl,x,y,z]; simp
    rw [gain]; dsimp only [A]; rcases signs with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;>
      norm_num [max_def] <;> split_ifs <;> nlinarith [sq_nonneg b,sq_nonneg c]

end MathlibExt.Probability
