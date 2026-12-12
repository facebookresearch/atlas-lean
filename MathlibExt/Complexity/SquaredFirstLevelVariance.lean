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

private lemma sign_moments {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    let L := fun x : BoolCube n => ∑ j ∈ S, a j * cubeVal (x j)
    (𝔼 x, L x ^ 2) = ∑ j ∈ S, a j ^ 2 ∧
      (𝔼 x, L x ^ 4) = 3*(∑ j ∈ S, a j ^ 2)^2 - 2*∑ j ∈ S, a j ^ 4 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S out ih =>
    let t := fun x : BoolCube n => ∑ j ∈ S,a j*cubeVal (x j)
    let z := fun x : BoolCube n => a i*cubeVal (x i)
    have same x : t (flipCoord x i)=t x := by
      dsimp only [t]; apply sum_congr rfl; intro j hj
      rw [flipCoord_apply_of_ne _ (by rintro rfl; exact out hj)]
    have opp x : z (flipCoord x i)= -z x := by simp [z]
    have sq x : z x^2=a i^2 := by cases h : x i <;> simp [z,h,cubeVal]
    have sym (k : ℕ) : 2*(𝔼 x,(z x+t x)^k) = 𝔼 x, ((z x+t x)^k+(-z x+t x)^k) := by
      have h := expect_comp_flipCoord (fun x => (z x+t x)^k) i
      simp only [opp,same] at h; rw [expect_add_distrib,h]; ring
    have h2 := sym 2; have h4 := sym 4
    have id2 x : (z x+t x)^2+(-z x+t x)^2=2*a i^2+2*t x^2 := by nlinarith [sq x]
    have id4 x : (z x+t x)^4+(-z x+t x)^4=2*(a i)^4+(12*a i^2)*t x^2+2*t x^4 := by
      calc _ = 2*(z x^2)^2+(12*z x^2)*t x^2+2*t x^4 := by ring
           _ = _ := by rw [sq]; ring
    simp only [id2,expect_add_distrib,Fintype.expect_const, ← mul_expect] at h2
    simp only [id4,expect_add_distrib,Fintype.expect_const, ← mul_expect] at h4
    change (𝔼 x,t x^2)=_ ∧ (𝔼 x,t x^4)=_ at ih
    simp only [sum_insert out]; constructor
    · change (𝔼 x,(z x+t x)^2)=_; linarith [ih.1]
    · change (𝔼 x,(z x+t x)^4)=_; rw [ih.1,ih.2] at h4; linarith only [h4]

/-- **Variance of the squared linear predictor in the FKN argument.**
On independent fair bits, take the linear projection of a sign rule: its weights are
the singleton Fourier coefficients. Half the variance of the squared linear score equals
the square of its total singleton weight minus the sum of the fourth powers of the
individual weights. The same identity holds for a real response without a sign restriction.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, proof of the FKN Theorem, displayed variance identity, p. 252. The displayed
identity concerns the linear part of a Boolean-valued function. The same identity for singleton
coefficients of any real score is proved here. -/
theorem squared_first_level_variance {n : ℕ} (f : BoolCube n → ℝ) :
    let a := fun i : Fin n => boolFourierCoeff n f {i}
    let L := fun x : BoolCube n => ∑ i, a i * cubeVal (x i)
    boolVariance (fun x => L x ^ 2) / 2 = (∑ i, a i ^ 2)^2 - ∑ i, a i ^ 4 := by
  intro a L
  obtain ⟨h2,h4⟩ := sign_moments a univ
  rw [boolVariance_eq_expect_sq_sub_sq]; change ((𝔼 x,(L x^2)^2)-(𝔼 x,L x^2)^2)/2=_
  simp only [← pow_mul]; change ((𝔼 x,L x^4)-(𝔼 x,L x^2)^2)/2=_
  change (𝔼 x,L x^2)=_ at h2; change (𝔼 x,L x^4)=_ at h4; rw [h4,h2]; ring

end BooleanCube
