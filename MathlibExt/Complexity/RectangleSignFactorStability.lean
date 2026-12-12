/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Rectangle violations bound the distance from a product of row and column signs.**
For a sign table on finite nonempty sets of rows and columns, let $e$ be the probability that
four uniform rectangle corners have negative product (the two rows and two columns are sampled
independently). Some anchor row and column give a sign factorization at distance at most $e$.
Conversely every sign factorization has distance at least $e/4$. Zero violations mean exact
factorization.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.29(a–c), p. 38, asks for the four-point identity for affine
signs on the binary cube. The distinct product-space criterion for a sign table to separate into
row and column signs, and the two-sided comparison of its least disagreement with uniform
rectangle violations, are proved here; this rectangle criterion is not the exercise's affinity
test. -/
theorem rectangle_sign_factor_stability {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (f : I → J → ℝ) (sign : ∀ i j, f i j = 1 ∨ f i j = -1) :
    let err := fun (g : I → ℝ) (h : J → ℝ) => 𝔼 i,𝔼 j,if f i j=g i*h j then (0:ℝ) else 1
    let bad := fun a b i j => if f a b*f a j*f i b*f i j= -1 then (1:ℝ) else 0
    let e := 𝔼 a,𝔼 b,𝔼 i,𝔼 j,bad a b i j
    (∃ a b,err (fun i => f i b) (fun j => f a b*f a j)≤e) ∧
      (∀ g h,(∀ i,g i=1 ∨ g i= -1) → (∀ j,h j=1 ∨ h j= -1) → e≤4*err g h) ∧
      (e=0 ↔ ∃ (g : I → ℝ) (h : J → ℝ),(∀ i,g i=1 ∨ g i= -1) ∧ (∀ j,h j=1 ∨ h j= -1) ∧
        ∀ i j,f i j=g i*h j) := by
  classical
  intro err bad e
  have anchor a b i j : (if f i j=f i b*(f a b*f a j) then (0:ℝ) else 1)=bad a b i j := by
    dsimp only [bad]; rcases sign i j with h|h <;> rcases sign a b with k|k <;>
      rcases sign i b with l|l <;> rcases sign a j with m|m <;> rw [h,k,l,m] <;> norm_num
  have avg : (𝔼 a,𝔼 b,err (fun i => f i b) (fun j => f a b*f a j))=e := by
    dsimp only [err,e]; simp_rw [anchor]
  have one : ∃ a b,err (fun i => f i b) (fun j => f a b*f a j)≤e := by
    obtain ⟨a,_,ha⟩ := exists_le_of_expect_le univ_nonempty avg.le
    obtain ⟨b,_,hb⟩ := exists_le_of_expect_le univ_nonempty ha
    exact ⟨a,b,hb⟩
  have nonneg (g : I → ℝ) (h : J → ℝ) : 0≤err g h :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split_ifs <;> norm_num
  have upper (g : I → ℝ) (h : J → ℝ) (gs : ∀ i,g i=1 ∨ g i= -1)
      (hs : ∀ j,h j=1 ∨ h j= -1) : e≤4*err g h := by
    let d := fun i j => if f i j=g i*h j then (0:ℝ) else 1
    have point a b i j : bad a b i j≤d a b+d a j+d i b+d i j := by
      have dz u v : 0≤d u v := by dsimp [d]; split_ifs <;> norm_num
      have bz : bad a b i j≤1 := by dsimp [bad]; split_ifs <;> norm_num
      by_cases all : f a b=g a*h b ∧ f a j=g a*h j ∧ f i b=g i*h b ∧ f i j=g i*h j
      · obtain ⟨v,w,x,y⟩ := all
        have prod : f a b*f a j*f i b*f i j=1 := by
          rw [v,w,x,y]; rcases gs a with m|m <;> rcases gs i with n|n <;>
            rcases hs b with l|l <;> rcases hs j with z|z <;> rw [m,n,l,z] <;> norm_num
        dsimp only [bad]; rw [prod]; norm_num [d,v,w,x,y]
      · dsimp only [d]; split_ifs <;> norm_num at * <;> grind
    have v := expect_le_expect (s := univ) fun a _ => expect_le_expect (s := univ) fun b _ =>
      expect_le_expect (s := univ) fun i _ => expect_le_expect (s := univ) fun j _ => point a b i j
    simp_rw [expect_add_distrib,Fintype.expect_const] at v
    have swap : (𝔼 b,𝔼 i,d i b)=𝔼 i,𝔼 b,d i b := by rw [expect_comm]
    rw [swap] at v; change _ ≤ 4*(𝔼 i,𝔼 j,d i j); linarith only [v]
  refine ⟨one,upper,⟨?_,?_⟩⟩
  · intro z; obtain ⟨a,b,v⟩ := one; rw [z] at v
    have hit := le_antisymm v (nonneg ..)
    refine ⟨fun i => f i b,fun j => f a b*f a j,fun i => sign i b,?_,?_⟩
    · intro j; rcases sign a b with l|l <;> rcases sign a j with s|s <;> norm_num [l,s]
    · intro i j
      have ei := (expect_eq_zero_iff_of_nonneg (fun i _ => expect_nonneg
        (fun j _ => by positivity))).mp hit i (mem_univ _)
      have ej := (expect_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp ei j (mem_univ _)
      split_ifs at ej <;> simp_all
  · rintro ⟨g,h,gs,hs,eq⟩; have v := upper g h gs hs
    have z : err g h=0 := by dsimp only [err]; simp [eq]
    have pe : 0≤e := avg ▸ expect_nonneg (fun _ _ => expect_nonneg (fun _ _ => nonneg ..))
    linarith only [v,pe,z]

end BooleanCube
