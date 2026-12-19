/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

open scoped BigOperators

/-- **Translated correlations have sharp bounds given by the squared Walsh multipliers.**
For a fixed real cube table $h$, test any $f$ by its inner product with every translate of $h$.
The mean square of the measurements lies between $a$ and $b$ times the energy of $f$, for all
$f$, exactly when each squared coefficient of $h$ lies in $[a,b]$. The measurement map is
injective precisely when none of these coefficients vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the Walsh coefficients of cube convolution.
The necessary and sufficient lower and upper energy bounds for testing against all translates,
and the exact reconstruction criterion, are proved here. -/
theorem translated_cube_frame_bounds {n : ℕ} (h : BoolCube n → ℝ) (a b : ℝ) :
    let M := fun (f : BoolCube n → ℝ) z => 𝔼 x,f x*h (cubeMul z x)
    let E := fun f : BoolCube n → ℝ => 𝔼 x,f x^2
    ((∀ f,a*E f ≤ E (M f) ∧ E (M f) ≤ b*E f) ↔
      ∀ S,boolFourierCoeff n h S^2 ∈ Set.Icc a b) ∧
      (Function.Injective M ↔ ∀ S,boolFourierCoeff n h S≠0) := by
  classical
  intro M E
  have cf f S : boolFourierCoeff n (M f) S=boolFourierCoeff n f S*boolFourierCoeff n h S :=
    boolFourierCoeff_boolConv f h S
  have form f : E (M f)=∑ S,boolFourierCoeff n f S^2*boolFourierCoeff n h S^2 := by
    dsimp only [E]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [cf,mul_pow]
  constructor
  · constructor
    · intro bounds S; have v := bounds (cubeChi n S)
      rw [form] at v; dsimp only [E] at v; rw [expect_sq_eq_sum_boolFourierCoeff_sq] at v
      simpa [boolFourierCoeff_cubeChi,ite_pow,ite_mul] using v
    · intro bounds f; rw [form]; dsimp only [E]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]
      simp only [mul_sum]; constructor
      · apply sum_le_sum; intro S _; rw [mul_comm a]
        exact mul_le_mul_of_nonneg_left (bounds S).1 (sq_nonneg _)
      · apply sum_le_sum; intro S _; rw [mul_comm b]
        exact mul_le_mul_of_nonneg_left (bounds S).2 (sq_nonneg _)
  · constructor
    · intro inj S zero
      have eq : M (cubeChi n S)=M (fun _ => 0) := by
        apply boolFourierCoeff_injective; funext T
        simp only [cf,boolFourierCoeff_const,boolFourierCoeff_cubeChi]
        by_cases e : S=T <;> simp_all
      have v := congrFun (inj eq) (fun _ => true); simp [cubeChi] at v
    · intro nz f g eq; apply boolFourierCoeff_injective; funext S
      exact mul_right_cancel₀ (nz S) (by
         simpa only [cf] using congrArg (fun F => boolFourierCoeff n F S) eq)

end BooleanCube
