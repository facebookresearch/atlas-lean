/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real
open scoped BigOperators

/-- **Three-label projective log-odds radius from edge ranges and oriented cycles.**
For a nonempty finite family of ternary laws write $a,b,c$ for the cyclic pairwise log
odds, so $a+b+c=0$ for each law. To approximate all three log odds with one positive
report, the least uniform error is the maximum of five numbers: half the three coordinate
ranges, the average of their upper endpoints, and minus the average of their lower
endpoints. Every strip-feasible triple summing to zero comes from a normalized report.
Writing $D$ for the largest coordinate range (the family diameter), the radius lies in
$[D/2,2D/3]$. For positive diameter the upper bound is attained exactly when the upper
endpoints sum to $2D$ or the lower endpoints sum to $-2D$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, interprets a density on the cube as likelihood weights
for averaging. The exact minimax log-odds radius and its sharp diameter bound for a finite
ternary family is proved here. -/
theorem ternary_projective_odds_center {I : Type*} [Fintype I] [Nonempty I] (a b c : I → ℝ)
    (cycle : ∀ i, a i + b i + c i = 0) :
    let hi := fun f : I → ℝ => univ.sup' univ_nonempty f
    let lo := fun f : I → ℝ => univ.inf' univ_nonempty f
    let R := max (max ((hi a-lo a)/2) ((hi b-lo b)/2))
      (max ((hi c-lo c)/2) (max ((hi a+hi b+hi c)/3) (-(lo a+lo b+lo c)/3)))
    let D := max (hi a-lo a) (max (hi b-lo b) (hi c-lo c))
    let fit := fun r x y z => x+y+z=0 ∧ ∀ i,|x-a i|≤r ∧ |y-b i|≤r ∧ |z-c i|≤r
    ((∀ r,(∃ x y z,fit r x y z) ↔ R≤r) ∧
      ∀ r x y z,fit r x y z → ∃ p q s : ℝ,0<p ∧ 0<q ∧ 0<s ∧ p+q+s=1 ∧
        log (p/q)=x ∧ log (q/s)=y ∧ log (s/p)=z) ∧ D/2≤R ∧ R≤2*D/3 ∧ (0<D →
        (R=2*D/3 ↔ hi a+hi b+hi c=2*D ∨ lo a+lo b+lo c= -(2*D))) := by
  classical
  intro hi lo R D fit
  have band f x r : (∀ i,|x-f i|≤r) ↔ hi f-r≤x ∧ x≤lo f+r := by
    constructor
    · intro h; obtain ⟨i,_,maxi⟩ := exists_max_image univ f univ_nonempty
      obtain ⟨j,_,minj⟩ := exists_min_image univ f univ_nonempty
      have u : hi f≤f i := Finset.sup'_le _ _ maxi; have l : f j≤lo f := Finset.le_inf' _ _ minj
      have p := abs_le.mp (h i); have q := abs_le.mp (h j)
      constructor <;> linarith only [p.1,q.2,u,l]
    · rintro ⟨l,u⟩ i; have v : f i≤hi f := le_sup' _ (mem_univ i)
      have w : lo f≤f i := inf'_le _ (mem_univ i); exact abs_le.mpr ⟨by linarith,by linarith⟩
  have eq r : R≤r ↔ hi a-r≤lo a+r ∧ hi b-r≤lo b+r ∧ hi c-r≤lo c+r ∧
      (hi a-r)+(hi b-r)+(hi c-r)≤0 ∧ 0≤(lo a+r)+(lo b+r)+(lo c+r) := by
    dsimp only [R]; simp only [max_le_iff]; constructor
    · rintro ⟨⟨a,b⟩,c,d,e⟩; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨a,b,c,d,e⟩; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
  refine ⟨⟨fun r => ?_,fun r x y z h => ?_⟩,?_⟩
  · rw [eq]; constructor
    · rintro ⟨x,y,z,zero,all⟩
      obtain ⟨al,au⟩ := (band a x r).mp (fun i => (all i).1)
      obtain ⟨bl,bu⟩ := (band b y r).mp (fun i => (all i).2.1)
      obtain ⟨cl,cu⟩ := (band c z r).mp (fun i => (all i).2.2)
      exact ⟨al.trans au,bl.trans bu,cl.trans cu,by linarith,by linarith⟩
    · rintro ⟨a0,b0,c0,l,u⟩
      let x := max (hi a-r) (-(lo b+r)-(lo c+r))
      let y := max (hi b-r) (-x-(lo c+r))
      have xL : hi a-r≤x := le_max_left ..
      have xU : x≤lo a+r := max_le a0 (by linarith only [u])
      have x1 : x≤ -(hi b-r)-(hi c-r) := max_le (by linarith only [l]) (by linarith only [b0,c0])
      have x2 : -(lo b+r)-(lo c+r)≤x := le_max_right ..
      have yL : hi b-r≤y := le_max_left ..
      have yU : y≤lo b+r := max_le b0 (by linarith only [x2])
      have y1 : y≤ -x-(hi c-r) := max_le (by linarith only [x1]) (by linarith only [c0])
      have y2 : -x-(lo c+r)≤y := le_max_right ..
      refine ⟨x,y,-x-y,by ring,fun i => ⟨(band _ _ _).mpr ⟨xL,xU⟩ i,(band _ _ _).mpr ⟨yL,yU⟩ i,
        (band _ _ _).mpr ⟨by linarith only [y1],by linarith only [y2]⟩ i⟩⟩
  · let t := exp (x+y)+exp y+1; have pt : 0<t := by dsimp only [t]; positivity
    refine ⟨exp (x+y)/t,exp y/t,1/t,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
    · rw [←add_div,←add_div,div_self pt.ne']
    · rw [div_div_div_cancel_right₀ pt.ne',log_div (exp_pos _).ne' (exp_pos _).ne',
        log_exp,log_exp]; ring
    · rw [div_div_div_cancel_right₀ pt.ne',div_one,log_exp]
    · rw [div_div_div_cancel_right₀ pt.ne',one_div,log_inv,log_exp]; linarith only [h.1]
  · have aD : hi a-lo a≤D := le_max_left ..
    have bD : hi b-lo b≤D := (le_max_left ..).trans (le_max_right ..)
    have cD : hi c-lo c≤D := (le_max_right ..).trans (le_max_right ..)
    have top f i : f i≤hi f := le_sup' _ (mem_univ i)
    have bot f i : lo f≤f i := inf'_le _ (mem_univ i)
    have non : 0≤D := by
      let i := Classical.arbitrary I; linarith only [bot a i,top a i,aD]
    obtain ⟨j,_,mj⟩ := exists_max_image univ a univ_nonempty
    obtain ⟨k,_,mk⟩ := exists_min_image univ a univ_nonempty
    have right : hi a+hi b+hi c≤2*D := by
      have ha : hi a≤a j := sup'_le _ _ mj
      linarith only [ha,cycle j,bot b j,bot c j,bD,cD]
    have left : -(2*D)≤lo a+lo b+lo c := by
      have ha : a k≤lo a := le_inf' _ _ mk
      linarith only [ha,cycle k,top b k,top c k,bD,cD]
    have lb : D/2≤R := by
      dsimp only [D,R]; simp only [max_def]; split_ifs <;> linarith
    have ub : R≤2*D/3 := by
      dsimp only [R]; simp only [max_le_iff]
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
    refine ⟨lb,ub,fun pos => ⟨?_,?_⟩⟩
    · intro eq; by_contra! no; have gap1 := right.lt_of_ne no.1
      have gap2 := left.lt_of_ne no.2.symm
      have small : R<2*D/3 := by
        dsimp only [R]; simp only [max_lt_iff]
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
      exact small.ne eq
    · intro eq; apply le_antisymm ub; rcases eq with hiEq|loEq
      · have t : (hi a+hi b+hi c)/3≤R :=
          (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
        linarith only [hiEq,t]
      · have t : -(lo a+lo b+lo c)/3≤R :=
          (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
        linarith only [loEq,t]

end MathlibExt.Probability
