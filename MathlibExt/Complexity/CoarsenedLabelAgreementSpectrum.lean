/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Merging labels adds exactly the cross-class collisions under cube noise.**
Let $f$ label the uniform Boolean cube, $q$ merge its output labels, and $x,y$ be a
pair with independent coordinate correlations $\rho\in[-1,1]$. The probability that
the labels agree has Walsh expansion with the squared class-indicator coefficients
summed at each frequency. Coarsening adds precisely the probability that originally
distinct labels have the same image under $q$, even for negative $\rho$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.33(b), pp. 240–241, which asks for the equality between
simplex-valued stability and noisy label agreement on a common finite product space. On the
uniform Boolean cube the level decomposition, and the exact gain from merging labels as a
cross-label probability, are proved here. -/
theorem coarsened_label_agreement_spectrum {n : ℕ} {A B : Type*} [Fintype A]
    [DecidableEq A] [DecidableEq B] (f : BoolCube n → A) (q : A → B) (ρ : ℝ) (hr : |ρ| ≤ 1) :
    let K := fun x y : BoolCube n => ∏ i,(1+ρ*cubeVal (x i)*cubeVal (y i))/2
    let same := 𝔼 x,∑ y,K x y*(if f x=f y then (1:ℝ) else 0)
    let coarse := 𝔼 x,∑ y,K x y*(if q (f x)=q (f y) then (1:ℝ) else 0)
    let a := fun l S => boolFourierCoeff n (fun x => if f x=l then 1 else 0) S
    same=(∑ S : Finset (Fin n),ρ^S.card*∑ l,(a l S)^2) ∧
      coarse-same=(𝔼 x,∑ y,K x y*(if f x≠f y ∧ q (f x)=q (f y) then (1:ℝ) else 0)) ∧
      same≤coarse := by
  classical
  intro K same coarse a
  let v l (x : BoolCube n) : ℝ := if f x=l then 1 else 0
  have pair x y : (∑ l,v l x*v l y)=(if f x=f y then 1 else 0) := by
    dsimp [v]; rw [sum_eq_single (f x)]
    · simp [eq_comm]
    · intro b _ ne; simp [ne.symm]
    · simp
  have expr : same=∑ l,boolNoiseStab ρ (v l) := by
    dsimp [same]; simp_rw [← pair,mul_sum]; rw [show (fun x => ∑ y,∑ l,K x y*(v l x*v l y))=
      (fun x => ∑ l,∑ y,K x y*(v l x*v l y)) from funext fun _ => sum_comm]
    rw [expect_sum_comm]; apply sum_congr rfl; intro l _
    apply expect_congr rfl; intro x _; dsimp only [boolNoiseOp]; rw [mul_sum]
    apply sum_congr rfl; intro y _; ring
  constructor
  · rw [expr]; simp_rw [boolNoiseStab_eq_sum]; rw [sum_comm]; simp_rw [mul_sum]; rfl
  have gain : coarse-same=𝔼 x,∑ y,K x y*(if f x≠f y ∧ q (f x)=q (f y) then (1:ℝ) else 0) := by
    dsimp only [coarse,same]; rw [← expect_sub_distrib]; apply expect_congr rfl; intro x _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro y _; by_cases e : f x=f y <;> simp [e]
  refine ⟨gain,sub_nonneg.mp ?_⟩; rw [gain]; apply expect_nonneg; intro x _
  -- For fixed `x` the inner sum is the noise operator applied to an indicator of `y`.
  exact boolNoiseOp_nonneg hr (f := fun y => if f x≠f y ∧ q (f x)=q (f y) then (1:ℝ) else 0)
    (fun y => by split_ifs <;> norm_num) x

end BooleanCube
