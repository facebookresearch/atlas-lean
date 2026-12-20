/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The largest helpful coordinates give shortest positive threshold certificates.**
At a given cube input, fixing coordinate $i$ improves the worst completion score over the
all-adverse baseline by $|w_i|+w_i x_i$. For every budget up to the dimension the greatest
score guaranteed by revealing that many bits is attained by retaining the largest such
gains. A positive decision (ties accepted) can be certified within budget exactly when that
guaranteed score is nonnegative. There is a maximizing set of size $k$ in which every
retained gain is at least every omitted gain.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.2, p. 61, asks for threshold representations of basic Boolean
functions. The sharp budget test for a certificate guaranteeing a positive threshold decision,
with ties accepted, and characterization by the largest helpful coordinate contributions at the
given input are proved here. -/
theorem threshold_positive_certificate_cost {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : BoolCube n)
    (k : ℕ) (budget : k ≤ n) :
    let F := fun y : BoolCube n => b+∑ i,w i*cubeVal (y i)
    let gain := fun i => |w i|+w i*cubeVal (x i)
    let floor := fun A : Finset (Fin n) => b-(∑ i,|w i|)+∑ i∈A,gain i
    let cert := fun A : Finset (Fin n) => ∀ y,(∀ i∈A,y i=x i) → 0≤F y
    (∀ A,IsLeast {s : ℝ | ∃ y,(∀ i∈A,y i=x i) ∧ F y=s} (floor A)) ∧
      ∃ T : Finset (Fin n), T.card=k ∧ (∀ i∈T,∀ j∉T,gain j≤gain i) ∧
        (∀ U : Finset (Fin n),U.card≤k → floor U≤floor T) ∧
        ((∃ U : Finset (Fin n),U.card≤k ∧ cert U) ↔ 0≤floor T) := by
  classical
  intro F gain floor cert
  have small i (y : BoolCube n) : -|w i|≤w i*cubeVal (y i) := by
    cases y i <;> simp [neg_abs_le,le_abs_self]
  have pos i : 0≤gain i := by dsimp only [gain]; linarith only [small i x]
  have low A : IsLeast {s : ℝ | ∃ y,(∀ i∈A,y i=x i) ∧ F y=s} (floor A) := by
    let z := fun i => if i∈A then x i else decide (w i<0)
    have hit i : w i*cubeVal (z i) = -|w i|+(if i∈A then gain i else 0) := by
      by_cases m : i∈A <;> by_cases p : w i<0 <;>
        simp [z,m,p,gain,abs_of_neg,abs_of_nonneg,le_of_not_gt]
    have exactZ : F z=floor A := by
      dsimp only [F,floor]; simp_rw [hit,sum_add_distrib,sum_neg_distrib]; simp; ring
    refine ⟨⟨z,fun i h => ite_eq_left h,exactZ⟩,?_⟩; rintro _ ⟨y,eq,rfl⟩; rw [←exactZ]
    dsimp only [F]; apply add_le_add_right; apply sum_le_sum; intro i _; by_cases m : i∈A
    · simp [z,m,eq i m]
    · rw [hit,ite_eq_right m,add_zero]; exact small i y
  let K := (univ : Finset (Fin n)).powersetCard k
  have ne : K.Nonempty := powersetCard_nonempty.mpr (by simpa using budget)
  obtain ⟨T,ht,best⟩ := exists_max_image K floor ne
  have size : T.card=k := (mem_powersetCard.mp ht).2
  have rank i (hi : i∈T) j (hj : j∉T) : gain j≤gain i := by
    have nonempty := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    let S := insert j (T.erase i); have absent : j∉T.erase i := fun h => hj (mem_of_mem_erase h)
    have hs : S∈K := mem_powersetCard.mpr ⟨subset_univ _,by
      dsimp only [S]; rw [card_insert_of_notMem absent,card_erase_of_mem hi]; omega⟩
    have h := best S hs; dsimp only [floor,S] at h; rw [sum_insert absent] at h
    linarith only [h,sum_erase_add T gain hi]
  have opt U (hu : U.card≤k) : floor U≤floor T := by
    obtain ⟨V,uv,_,card⟩ := exists_subsuperset_card_eq (subset_univ U) hu (by simpa using budget)
    apply le_trans _ (best V (mem_powersetCard.mpr ⟨subset_univ _,card⟩)); dsimp only [floor]
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg uv (fun i _ _ => pos i)) _
  have cc A : cert A ↔ 0≤floor A := by
    obtain ⟨⟨z,eq,v⟩,rest⟩ := low A
    exact ⟨fun h => v ▸ h z eq,fun h y agree => h.trans (rest ⟨y,agree,rfl⟩)⟩
  exact ⟨low,T,size,rank,opt,⟨fun ⟨U,u,c⟩ => ((cc U).mp c).trans (opt U u),
    fun h => ⟨T,size.le,(cc T).mpr h⟩⟩⟩

end BooleanCube
