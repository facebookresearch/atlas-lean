/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma shift_coeff {n} (f : BoolCube n → ℝ) (z : BoolCube n) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f (cubeMul x z)) S = cubeChi n S z * boolFourierCoeff n f S := by
  simp only [boolFourierCoeff_eq_expect,mul_expect]
  rw [← expect_comp_cubeMul (fun x => cubeChi n S z*(f x*cubeChi n S x)) z]
  apply expect_congr rfl; intro x _; rw [cubeChi_cubeMul];
  have e := cubeChi_mul_self n S z; linear_combination -(f (cubeMul x z)*cubeChi n S x)*e

/-- **Three queries for parities on a quotient cube.** Fix a homomorphism from a finite
group into the sign cube (coordinatewise multiplication). The allowed parities are products
of coordinate signs that are identically one on its image. For a sign-valued oracle $f$,
choose independent uniform inputs $x,y$ and a uniform group element with image $z$. Accept
when $f(x)f(y)=f(xyz)$. Every allowed parity passes surely. If acceptance is at least
$1-\varepsilon$ with $\varepsilon<1/2$, then some allowed parity disagrees with $f$ on
at most an $\varepsilon$ fraction of the cube.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.15(a), p. 197, asks for a three-query, rate-one tester for
parities annihilating a binary subspace. Theorem 1.30, pp. 32–33, is the BLR linearity bound.
The homomorphism-sampled test and its guarantee for acceptance above one half are proved here. -/
theorem quotient_parity_test {n : ℕ} {G : Type*} [Group G] [Fintype G] (θ : G → BoolCube n)
    (hom : ∀ a b, θ (a * b) = cubeMul (θ a) (θ b)) :
    let allowed := fun S : Finset (Fin n) => ∀ r, cubeChi n S (θ r) = 1
    let acc := fun f : BoolCube n → ℝ => 𝔼 r : G, 𝔼 x, 𝔼 y,
      if f x * f y = f (cubeMul (cubeMul x y) (θ r)) then (1:ℝ) else 0
    (∀ S, allowed S → acc (cubeChi n S) = 1) ∧ ∀ (f : BoolCube n → ℝ),
      (∀ x, f x = 1 ∨ f x = -1) → ∀ ε : ℝ, ε < 1/2 → 1 - ε ≤ acc f →
        ∃ S, allowed S ∧ boolDist f (cubeChi n S) ≤ ε := by
  classical
  intro allowed acc; constructor
  · intro S h; change ∀ r, cubeChi n S (θ r) = 1 at h; simp [acc,cubeChi_cubeMul,h]
  intro f sign ε he pass
  let a := boolFourierCoeff n f
  have orth (S) : (𝔼 r, cubeChi n S (θ r)) = if allowed S then 1 else 0 := by
    split
    · rename_i h; change ∀ r, cubeChi n S (θ r) = 1 at h; simp [h]
    · rename_i h; obtain ⟨b,bad⟩ := not_forall.mp h
      have neg := (cubeChi_eq_one_or_neg_one S (θ b)).resolve_left bad
      have eq := Fintype.expect_equiv (Equiv.mulRight b) (fun r => cubeChi n S (θ (r*b)))
        (fun r => cubeChi n S (θ r)) (fun _ => rfl)
      simp only [hom,cubeChi_cubeMul,neg,mul_neg, mul_one,expect_neg_distrib] at eq; linarith
  have corr (r : G) : (𝔼 x, 𝔼 y, f x*f y*f (cubeMul (cubeMul x y) (θ r))) =
      ∑ S, cubeChi n S (θ r) * a S ^ 3 := by
    let g x := f (cubeMul x (θ r))
    calc _ = 𝔼 x, f x * boolConv f g x := by simp only [boolConv,g,mul_expect,mul_assoc]
         _ = _ := by
           rw [expect_mul_eq_sum_boolFourierCoeff_mul]; apply sum_congr rfl; intro S _
           rw [boolFourierCoeff_boolConv,shift_coeff]; dsimp [a]; ring
  have eq x y r : (if f x * f y = f (cubeMul (cubeMul x y) (θ r)) then (1:ℝ) else 0) =
      1/2 + (1/2)*(f x*f y*f (cubeMul (cubeMul x y) (θ r))) := by
    rcases sign x with h|h <;> rcases sign y with j|j <;>
      rcases sign (cubeMul (cubeMul x y) (θ r)) with k|k <;> norm_num [h,j,k]
  have formula : acc f =
      1/2 + (1/2)* ∑ S, (if allowed S then 1 else 0) * a S^3 := by
    dsimp only [acc]; simp_rw [eq]
    simp only [expect_add_distrib,Fintype.expect_const, ← mul_expect,
      corr,expect_sum_comm, ← expect_mul,orth]
  let A := univ.filter allowed
  have non : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ => cubeChi_empty ..⟩⟩
  obtain ⟨S,hs,maxS⟩ := exists_max_image A a non
  have mass : ∑ T, a T^2 = 1 := by
    rw [show (∑ T, a T^2) = 𝔼 x, f x^2 from (expect_sq_eq_sum_boolFourierCoeff_sq f).symm]
    simp [show ∀ x, f x^2 = 1 by intro x; rcases sign x with h|h <;> simp [h]]
  have le : (∑ T, (if allowed T then 1 else 0)*a T^3) ≤ max 0 (a S) := by
    calc _ ≤ ∑ T, max 0 (a S)*a T^2 := sum_le_sum fun T _ => by
           split
           · rename_i h; rw [one_mul,pow_succ']; exact mul_le_mul_of_nonneg_right
               ((maxS T (mem_filter.mpr ⟨mem_univ _,h⟩)).trans (le_max_right ..)) (sq_nonneg _)
           · simp [mul_nonneg (le_max_left ..) (sq_nonneg _)]
         _ = _ := by rw [← mul_sum,mass,mul_one]
  refine ⟨S,(mem_filter.mp hs).2,?_⟩; rw [boolDist_cubeChi_eq sign]; rw [formula] at pass
  change 1/2 - 1/2*a S ≤ ε; rcases le_total (a S) 0 with h|h
  · rw [max_eq_left h] at le; linarith
  · rw [max_eq_right h] at le; linarith

end BooleanCube
