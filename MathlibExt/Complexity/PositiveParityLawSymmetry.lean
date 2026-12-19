/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A symmetric positive parity score must have a common sign-reversing input.**
Sum any finite collection of cube characters with strictly positive weights. Its uniform
value distribution is symmetric about zero if and only if one input makes every selected
character negative. Translation by that input then negates the score everywhere. The sum
of the maximum and minimum scores equals twice the least total weight of characters that
remain positive at an input. For masks consisting of two distinct vertices, symmetry is
therefore equivalent to the existence of a two-coloring separating every selected edge.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks for a moment identity for a linear cube
score. The symmetry criterion for positive sums of arbitrary parities and its endpoint deficit
are proved here. -/
theorem positive_parity_law_symmetry {n : ℕ} (B : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) (pos : ∀ S ∈ B, 0 < w S) :
    let f := fun x : BoolCube n => ∑ S∈B,w S*cubeChi n S x
    let M := ∑ S∈B,w S; let bad := fun x => ∑ S∈B with cubeChi n S x=1,w S
    let sym := ∀ t : ℝ,(univ.filter fun x => f x=t).card=(univ.filter fun x => f x= -t).card
    let neg := fun a => ∀ S∈B,cubeChi n S a= -1
    (∃ a,IsLeast (Set.range f) (f a) ∧ IsGreatest (Set.range f) M ∧ f a+M=2*bad a ∧
      ∀ x,bad a≤bad x) ∧ (sym ↔ ∃ a,neg a) ∧ (sym ↔ ∃ a,∀ x,f (cubeMul x a)= -f x) ∧
      ((∀ S∈B,∃ i j : Fin n,i≠j ∧ S={i,j}) →
        (sym ↔ ∃ a : BoolCube n,∀ i j : Fin n,i≠j → ({i,j}:Finset (Fin n))∈B → a i≠a j)) := by
  classical
  intro f M bad sym neg
  have upper x : f x≤M := by
    apply sum_le_sum; intro S h; rcases cubeChi_eq_one_or_neg_one S x with e|e <;> rw [e] <;>
      nlinarith only [pos S h]
  let top : BoolCube n := fun _ => true
  have ft : f top=M := by simp [f,M,top,cubeChi,cubeVal]
  have gap x : f x+M=2*bad x := by
    dsimp only [f,M,bad]; rw [sum_filter,mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro S _
    rcases cubeChi_eq_one_or_neg_one S x with e|e <;> norm_num [e]; ring
  have reverse a (ha : neg a) x : f (cubeMul x a)= -f x := by
    dsimp only [f]; rw [←sum_neg_distrib]; apply sum_congr rfl; intro S h
    rw [cubeChi_cubeMul,ha S h]; ring
  have symmetric a (rev : ∀ x,f (cubeMul x a)= -f x) : sym := by
    intro t; apply card_bij' (fun x _ => cubeMul x a) (fun x _ => cubeMul x a)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(rev x).trans (congrArg Neg.neg (mem_filter.mp hx).2)⟩
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _,by rw [rev,(mem_filter.mp hx).2,neg_neg]⟩
    · intro x _; exact cubeMul_cubeMul_self ..
    · intro x _; exact cubeMul_cubeMul_self ..
  have criterion : sym ↔ ∃ a,neg a := by
    constructor
    · intro e; have p := card_pos.mpr
        (show (univ.filter fun x => f x=M).Nonempty from ⟨top,by simp [ft]⟩)
      rw [e M] at p; obtain ⟨a,h⟩ := card_pos.mp p; have g := gap a; rw [(mem_filter.mp h).2] at g
      have zero : bad a=0 := by linarith only [g]
      refine ⟨a,fun S hs => ?_⟩; rcases cubeChi_eq_one_or_neg_one S a with eq|eq
      · have j : S∈B.filter (fun T => cubeChi n T a=1) := mem_filter.mpr ⟨hs,eq⟩
        have le : w S≤bad a := single_le_sum (fun T h => (pos T (mem_filter.mp h).1).le) j
        exact False.elim ((pos S hs).not_ge (le.trans_eq zero))
      · exact eq
    · rintro ⟨a,e⟩; exact symmetric a (reverse a e)
  obtain ⟨a,_,small⟩ := exists_min_image univ f univ_nonempty
  refine ⟨⟨a,⟨Set.mem_range_self _,fun _ ⟨x,h⟩ => h ▸ small x (mem_univ _)⟩,
    ⟨⟨top,ft⟩,fun _ ⟨x,h⟩ => h ▸ upper x⟩,gap a,fun x => by
      linarith only [gap a,gap x,small x (mem_univ _)]⟩,
    criterion,⟨fun h => by obtain ⟨b,e⟩ := criterion.mp h; exact ⟨b,reverse b e⟩,
      fun ⟨b,e⟩ => symmetric b e⟩,?_⟩
  intro pairs; rw [criterion]; have edge i j (h : i≠j) (a : BoolCube n) :
      cubeChi n {i,j} a= -1 ↔ a i≠a j := by
        cases p : a i <;> cases q : a j <;> norm_num [cubeChi,cubeVal,h,p,q]
  constructor
  · rintro ⟨b,h⟩; exact ⟨b,fun i j ne mem => (edge i j ne b).mp (h _ mem)⟩
  · rintro ⟨b,h⟩; refine ⟨b,?_⟩; intro S hs; obtain ⟨i,j,ne,rfl⟩ := pairs S hs
    exact (edge i j ne b).mpr (h _ _ ne hs)

end BooleanCube
