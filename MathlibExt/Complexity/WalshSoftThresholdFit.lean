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

/-- **The Walsh one-norm penalty has a unique soft-threshold minimizer.**
Penalize uniform squared prediction error by twice a nonnegative price times the sum of
absolute Walsh coefficients. Each fitted coefficient moves toward zero by that price,
stopping at zero. For every competing real table the excess objective dominates its mean
squared distance to the fit, proving uniqueness even at threshold ties and at price zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.16, p. 87, asks for spectral concentration in terms of the
Fourier one-norm. R. Tibshirani, *Regression shrinkage and selection via the lasso*, J. R. Stat.
Soc. B 58 (1996), §2.2, eq. (3), and §10, eq. (13) (not read; unverified): for an orthonormal
design the lasso estimate is the soft threshold of the least-squares coefficients. The Walsh
characters are orthonormal under the uniform expectation: Parseval's Theorem, O'Donnell, §1.4,
p. 26 (not read; unverified). -/
theorem walsh_soft_threshold_fit {n : ℕ} (f : BoolCube n → ℝ) (u : ℝ) (hu : 0 ≤ u) :
    let c := boolFourierCoeff n f
    let soft := fun a : ℝ => if u<a then a-u else if a< -u then a+u else 0
    let J := fun g : BoolCube n → ℝ => (𝔼 x,(f x-g x)^2)+2*u*∑ S,|boolFourierCoeff n g S|
    ∃ g : BoolCube n → ℝ,(∀ S,boolFourierCoeff n g S=soft (c S)) ∧
      (∀ S,boolFourierCoeff n g S=0 ↔ |c S| ≤ u) ∧
      (∀ h,(𝔼 x,(h x-g x)^2) ≤ J h-J g) ∧ ∀ h,J h=J g ↔ h=g := by
  classical
  intro c soft J
  let g := fun x => ∑ S,soft (c S)*cubeChi n S x
  have cf S : boolFourierCoeff n g S=soft (c S) := boolFourierCoeff_sum_mul_cubeChi ..
  let j := fun a b : ℝ => (a-b)^2+2*u*|b|
  have gap a b : (b-soft a)^2 ≤ j a b-j a (soft a) := by
    dsimp only [j,soft]; split_ifs with h h
    · rw [abs_of_pos (sub_pos.mpr h)]
      nlinarith only [mul_nonneg hu (sub_nonneg.mpr (le_abs_self b))]
    · rw [abs_of_neg (by linarith : a+u<0)]
      nlinarith only [mul_nonneg hu (by linarith only [neg_le_abs b] : 0 ≤ |b|+b)]
    · have bound : |a|≤u := abs_le.mpr ⟨by linarith,by linarith⟩
      have e := mul_le_mul_of_nonneg_right bound (abs_nonneg b)
      rw [←abs_mul] at e; simp only [abs_zero,mul_zero,sub_zero,add_zero]
      nlinarith only [(le_abs_self (a*b)).trans e]
  have sep h : J h=∑ S,j (c S) (boolFourierCoeff n h S) := by
    dsimp only [J,j,c]; rw [expect_sq_eq_sum_boolFourierCoeff_sq,mul_sum,sum_add_distrib]
    simp_rw [boolFourierCoeff_sub]
  have lb h : (𝔼 x,(h x-g x)^2) ≤ J h-J g := by
    rw [sep,sep,←sum_sub_distrib,expect_sq_eq_sum_boolFourierCoeff_sq]
    simp_rw [boolFourierCoeff_sub,cf]; exact sum_le_sum fun S _ => gap ..
  refine ⟨g,cf,?_,lb,?_⟩
  · intro S; rw [cf,abs_le]; dsimp only [soft]; split_ifs <;> grind
  · intro h; refine ⟨fun e => ?_,fun e => by rw [e]⟩; funext x
    have v := lb h; rw [e,sub_self,expect_eq_sum_div_two_pow] at v
    have z : (∑ y,(h y-g y)^2)=0 := by
      have le := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp v
      exact le_antisymm (by linarith only [le]) (sum_nonneg fun _ _ => sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z x (mem_univ _)))

end BooleanCube
