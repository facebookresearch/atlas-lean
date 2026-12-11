/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open Classical in
/-- **A spectral norm gap recognizes affine membership.**
Let $A$ be a nonempty set of accepted words on the uniform $n$-bit cube and $f$ its zero-one
indicator. The sum of the absolute values of its Fourier coefficients is one precisely
when $A$ contains the bitwise ternary sum of every three of its words (the criterion for
being an affine subspace). Otherwise this sum is at least $3/2$. In sign notation the
ternary sum is the pointwise product of the three signs. There are no possible norm values
strictly between one and $3/2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 3.12, pp. 72–73, gives the affine-indicator Fourier formula.
Exercise 3.13, p. 86, asks for the spectral one-norm gap outside affine subspaces. The
recognition equivalence using ternary closure and the gap estimate are proved here. -/
theorem affine_membership_norm_gap {n : ℕ} (A : Finset (BoolCube n)) (ha : A.Nonempty) :
    let f := fun x : BoolCube n => if x ∈ A then (1:ℝ) else 0
    let L := ∑ S, |boolFourierCoeff n f S|
    let closed := ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, cubeMul (cubeMul x y) z ∈ A
    (closed → L=1) ∧ (¬closed → 3/2 ≤ L) := by
  classical
  intro f L closed; let a := boolFourierCoeff n f
  constructor
  · intro stable; obtain ⟨z,hz⟩ := ha
    have coef S : |a S| = a S*cubeChi n S z := by
      by_cases all : ∀ y ∈ A,cubeChi n S y=cubeChi n S z
      · have pt x : f x*cubeChi n S x = f x*cubeChi n S z := by
          by_cases h : x ∈ A <;> simp [f,h,all x]
        have eq : a S = (𝔼 x,f x)*cubeChi n S z := by
          dsimp [a]; rw [boolFourierCoeff_eq_expect]; simp_rw [pt, ← expect_mul]
        have nn : 0 ≤ 𝔼 x,f x := expect_nonneg fun x _ => by dsimp [f]; split <;> norm_num
        rcases cubeChi_eq_one_or_neg_one S z with s|s <;> simp [eq,s,abs_of_nonneg nn]
      · push Not at all; obtain ⟨y,hy,h⟩ := all; let d := cubeMul y z
        have flip : cubeChi n S d = -1 := by
          dsimp [d]; rw [cubeChi_cubeMul]; rcases cubeChi_eq_one_or_neg_one S y with u|u <;>
            rcases cubeChi_eq_one_or_neg_one S z with v|v <;> simp_all
        have mem x : cubeMul x d ∈ A ↔ x ∈ A := by
          have stay (t) (ht : t ∈ A) : cubeMul t d ∈ A := by
            rw [cubeMul_comm t]; exact stable y hy z hz t ht
          exact ⟨fun h => by simpa using stay _ h,stay x⟩
        have eq x : f (cubeMul x d)=f x := by simp [f,mem]
        have e := expect_comp_cubeMul (fun x => f x*cubeChi n S x) d
        simp only [eq,cubeChi_cubeMul,flip,mul_neg,mul_one,expect_neg_distrib] at e
        have zero : a S=0 := by rw [show a S = 𝔼 x,f x*cubeChi n S x from
          boolFourierCoeff_eq_expect ..]; linarith
        simp [zero]
    change (∑ S, |a S|) = 1; simp_rw [coef]; rw [sum_boolFourierCoeff_mul_cubeChi]; simp [f,hz]
  · intro fail; change ¬ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, _ at fail; push Not at fail
    obtain ⟨x,hx,y,hy,z,hz,out⟩ := fail; let d := cubeMul (cubeMul x y) z
    let term S := cubeChi n S x+cubeChi n S y+cubeChi n S z-cubeChi n S d
    have cap S : |term S|=2 := by
      dsimp [term,d]; simp only [cubeChi_cubeMul]; rcases cubeChi_eq_one_or_neg_one S x with h|h <;>
        rcases cubeChi_eq_one_or_neg_one S y with u|u <;>
        rcases cubeChi_eq_one_or_neg_one S z with v|v <;>
        norm_num [h,u,v]
    have total : (∑ S, a S*term S)=3 := by
      simp only [term,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,a,
        sum_boolFourierCoeff_mul_cubeChi]
      norm_num [f,hx,hy,hz,show d ∉ A from out]
    have le := abs_sum_le_sum_abs (fun S => a S*term S) univ
    rw [total] at le; simp only [abs_mul,cap, ← sum_mul] at le
    change 3/2 ≤ ∑ S,|a S|; linarith [le_abs_self (3:ℝ)]

end BooleanCube
