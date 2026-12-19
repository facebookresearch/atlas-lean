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

/-- **Substring marginals determine fiber densities wherever the marginal is positive.**
Write a joint cube input as an observed bit block and a remaining block, using uniform
reference on each. Average the joint density over the remaining bits to get the marginal.
A zero marginal annihilates the entire row. Otherwise dividing the row by its marginal gives
the unique conditional density with the same weighted expectations for every test.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.29(a,b), p. 88, asks for the marginal and conditional
densities after observing a substring. Both are computed here with the observed and free
coordinates grouped into two bit blocks. The test identities, zero marginal case and uniqueness
of the normalized conditional law on positive fibers are proved here. -/
theorem substring_density_disintegration {m n : ℕ} (d : BoolCube m → BoolCube n → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (mass : (𝔼 x, 𝔼 y, d x y) = 1) :
    let M := fun x => 𝔼 y,d x y
    let C := fun x y => if M x=0 then 1 else d x y/M x
    (∀ x,0 ≤ M x) ∧ (𝔼 x,M x)=1 ∧ (∀ x,M x=0 ↔ ∀ y,d x y=0) ∧
      (∀ x,(∀ y,0 ≤ C x y) ∧ (𝔼 y,C x y)=1) ∧
      (∀ t : BoolCube m → BoolCube n → ℝ,(𝔼 x,𝔼 y,d x y*t x y)=(𝔼 x,M x*(𝔼 y,C x y*t x y))) ∧
      ∀ x,0<M x → ∀ q : BoolCube n → ℝ,
        (∀ t : BoolCube n → ℝ,M x*(𝔼 y,q y*t y)=𝔼 y,d x y*t y) ↔ q=C x := by
  classical
  intro M C
  have nn x : 0 ≤ M x := expect_nonneg fun y _ => hd x y
  have zero x : M x=0 ↔ ∀ y,d x y=0 := by
    dsimp only [M]; rw [Finset.expect_eq_zero_iff_of_nonneg fun y _ => hd x y]; simp
  have point x y : M x*C x y=d x y := by
    dsimp only [C]; split_ifs with e
    · rw [e,(zero x).mp e]; ring
    · field_simp
  have law x (t : BoolCube n → ℝ) : M x*(𝔼 y,C x y*t y)=𝔼 y,d x y*t y := by
    rw [mul_expect]; simp_rw [←mul_assoc,point]
  refine ⟨nn,mass,zero,?_,fun t => expect_congr rfl (fun x _ => (law x (t x)).symm),?_⟩
  · intro x; dsimp only [C]; split_ifs with e
    · simp
    · refine ⟨fun y => div_nonneg (hd ..) (nn _),?_⟩; rw [←expect_div]; exact div_self e
  · intro x pos q; refine ⟨fun h => ?_,fun e => e ▸ law x⟩; funext y
    have e := (h (fun z => if z=y then 1 else 0)).trans (law x (fun z => if z=y then 1 else 0)).symm
    apply mul_left_cancel₀ pos.ne' at e
    simp only [expect_eq_sum_div_two_pow,mul_ite,mul_one,mul_zero,sum_ite_eq',
      mem_univ,ite_true] at e
    exact (div_left_inj₀ (by positivity : (2:ℝ)^n≠0)).mp e

end BooleanCube
