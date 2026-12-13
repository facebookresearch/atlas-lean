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
open Finset
open scoped BigOperators

/-- **One- and two-hit pivotal-site shares determine every heterogeneous bias.**
For independent interior bits, site $i$ is pivotal for a threshold at one hit exactly
when all other trials fail, and at two hits exactly when one other trial succeeds. Cancel
the common all-fail probability and normalize each site's reading within its threshold.
These two histograms identify every nonconstant bias vector on finitely many, at least two, sites.
Two constant vectors always have identical shares, even when their common biases differ. The
readings are pivotal-event probabilities, not variance-weighted influences.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.45, p. 223, connects biased-cube influence to the
probability of pivotality; Exercise 8.24, p. 237, considers coordinate-specific biases. Recovery
from separately normalized pivotal-site shares at two count thresholds is proved here. -/
theorem two_threshold_pivotal_shares {I : Type*} [Fintype I] [DecidableEq I]
    (size : 2 ≤ Fintype.card I) (p q : I → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) :
    let X := fun (u : I → ℝ) i => (1-u i)⁻¹
    let Y := fun u i => X u i*(∑ j∈univ.erase i,u j/(1-u j))
    let norm := fun (f : I → ℝ) i => f i/(∑ j,f j)
    (norm (X p)=norm (X q) ∧ norm (Y p)=norm (Y q)) ↔
      p=q ∨ ((∀ i j,p i=p j) ∧ ∀ i j,q i=q j) := by
  classical
  intro X Y norm; let m : ℝ := Fintype.card I-1
  have pm : 0<m := by
    dsimp only [m]; have v : (2:ℝ)≤Fintype.card I := by exact_mod_cast size
    linarith only [v]
  have ne : (univ : Finset I).Nonempty :=
    card_pos.mp (by simpa using (show 0<Fintype.card I by omega))
  have px u (hu : ∀ i,u i∈Set.Ioo (0:ℝ) 1) i : 0<X u i := inv_pos.mpr (sub_pos.mpr (hu i).2)
  have py u (hu : ∀ i,u i∈Set.Ioo (0:ℝ) 1) i : 0<Y u i := by
    apply mul_pos (px u hu i); apply sum_pos (fun j _ => div_pos (hu j).1 (sub_pos.mpr (hu j).2))
    apply card_pos.mp; rw [card_erase_of_mem (mem_univ _),card_univ]; omega
  have form u (hu : ∀ i,u i∈Set.Ioo (0:ℝ) 1) i : Y u i=X u i*((∑ j,X u j)-X u i-m) := by
    have odds j : u j/(1-u j)=X u j-1 := by
      dsimp only [X]; field_simp [(sub_pos.mpr (hu j).2).ne']; ring
    dsimp only [Y]; simp_rw [odds,sum_sub_distrib]; rw [←sum_erase_add _ _ (mem_univ i)]
    simp [m,card_erase_of_mem (mem_univ i),Nat.cast_sub (show 1≤Fintype.card I by omega)]
  have scale f g (pf : ∀ i,0<f i) (pg : ∀ i,0<g i) (eq : norm f=norm g) :
      ∃ r>0,∀ i,g i=r*f i := by
    have sf := sum_pos (fun i _ => pf i) ne; have sg := sum_pos (fun i _ => pg i) ne
    refine ⟨(∑ i,g i)/(∑ i,f i),div_pos sg sf,fun i => ?_⟩
    have z := (div_eq_div_iff sf.ne' sg.ne').mp (congrFun eq i)
    field_simp [sf.ne']; linarith only [z]
  have recover i j (v : X p i=X q j) : p i=q j := by
    dsimp only [X] at v; simpa only [inv_inj,sub_right_inj] using v
  constructor
  · rintro ⟨a,b⟩; obtain ⟨r,pr,eq⟩ := scale _ _ (px p hp) (px q hq) a
    obtain ⟨s,_,vals⟩ := scale _ _ (py p hp) (py q hq) b
    have sum : (∑ j,X q j)=r*∑ j,X p j := by simp_rw [eq,←mul_sum]
    have line i : r*(r*((∑ j,X p j)-X p i)-m)=s*((∑ j,X p j)-X p i-m) := by
      apply mul_left_cancel₀ (px _ hp i).ne'; have v := vals i
      rw [form q hq,form p hp,sum,eq] at v; linear_combination v
    by_cases flat : ∀ i j,p i=p j
    · right; refine ⟨flat,fun i j => ?_⟩
      have same : X p i=X p j := by dsimp only [X]; rw [flat i j]
      have qq : X q i=X q j := by rw [eq,eq,same]
      simpa only [X,inv_inj,sub_right_inj] using qq
    · left; push Not at flat; obtain ⟨i,j,apart⟩ := flat
      have diff : X p i-X p j≠0 :=
        sub_ne_zero.mpr (fun w => apart (by simpa only [X,inv_inj,sub_right_inj] using w))
      have ratio : s=r^2 := by apply mul_right_cancel₀ diff; linear_combination line i-line j
      have rr : r=1 := by
        apply mul_left_cancel₀ (mul_pos pr pm).ne'; have v := line i
        rw [ratio] at v; linear_combination v
      exact funext fun j => recover j j (by rw [eq,rr,one_mul])
  · rintro (rfl|⟨flat,flat'⟩); · exact ⟨rfl,rfl⟩
    have uniform f (pf : ∀ i,0<f i) (ff : ∀ i j,f i=f j) i : norm f i=1/(Fintype.card I:ℝ) := by
      have sum : (∑ j,f j)=(Fintype.card I:ℝ)*f i := by simp_rw [ff _ i]; simp
      dsimp only [norm]; rw [sum]; field_simp [(pf i).ne']
    have one u (hu : ∀ i,u i∈Set.Ioo (0:ℝ) 1) (fix : ∀ i j,u i=u j) :
        (∀ i j,X u i=X u j) ∧ ∀ i j,Y u i=Y u j := by
      have a i j : X u i=X u j := by dsimp only [X]; rw [fix i j]
      exact ⟨a,fun i j => by rw [form _ hu,form _ hu,a i j]⟩
    have x := one p hp flat; have y := one q hq flat'; constructor <;> funext i
    · rw [uniform _ (px _ hp) x.1,uniform _ (px _ hq) y.1]
    · rw [uniform _ (py _ hp) x.2,uniform _ (py _ hq) y.2]

end MathlibExt.Probability
