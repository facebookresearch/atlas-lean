/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanProfileGradientTensorization
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity BooleanCube Finset Real
open scoped BigOperators

/-- The two-bit table `(b₀ + 2 b₁)/3`, with bits read as `0` and `1`. -/
private noncomputable def tbl (x : BoolCube 2) : ℝ := ((x 0).toNat + 2 * (x 1).toNat : ℝ) / 3

private lemma tbl_range (x : BoolCube 2) : tbl x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tbl; cases x 0 <;> cases x 1 <;> norm_num

private lemma tbl_grad (x : BoolCube 2) :
    ∑ i, ((tbl x - tbl (flipCoord x i)) / 2) ^ 2 = 1 / 36 + 1 / 9 := by
  simp only [Fin.sum_univ_two, tbl, flipCoord, Function.update_self,
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  cases x 0 <;> cases x 1 <;> norm_num

/-- With `U ≡ 1/3` the right-hand side is exactly `1/2`, and the theorem gives `1/3 ≤ 1/2`. -/
example : (𝔼 x, √((1 / 3 : ℝ) ^ 2 + ∑ i, ((tbl x - tbl (flipCoord x i)) / 2) ^ 2)) = 1 / 2 ∧
    (1 / 3 : ℝ) ≤ 𝔼 x, √((1 / 3 : ℝ) ^ 2 + ∑ i, ((tbl x - tbl (flipCoord x i)) / 2) ^ 2) := by
  have hrhs : (𝔼 x, √((1 / 3 : ℝ) ^ 2 + ∑ i, ((tbl x - tbl (flipCoord x i)) / 2) ^ 2)) = 1 / 2 := by
    simp only [tbl_grad, show (1 / 3 : ℝ) ^ 2 + (1 / 36 + 1 / 9) = (1 / 2) ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), expect_const univ_nonempty]
  refine ⟨hrhs, boolean_profile_gradient_tensorization (fun _ => 1 / 3) (fun _ _ => by norm_num)
    (fun a _ b _ => ?_) 2 tbl tbl_range⟩
  have : (1 / 3 : ℝ) ≤ √((1 / 3) ^ 2 + ((a - b) / 2) ^ 2) :=
    le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((a - b) / 2)])
  linarith

/-- Dimension zero: the gradient sum is empty and the theorem reads `U (f x) ≤ |U (f x)|`. -/
example (U : ℝ → ℝ) (pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ U t)
    (two : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, U ((a + b) / 2) ≤
      (√((U a) ^ 2 + ((a - b) / 2) ^ 2) + √((U b) ^ 2 + ((a - b) / 2) ^ 2)) / 2)
    (f : BoolCube 0 → ℝ) (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : BoolCube 0) :
    (∑ i, ((f x - f (flipCoord x i)) / 2) ^ 2) = 0 ∧ U (f x) ≤ |U (f x)| := by
  refine ⟨by simp, ?_⟩
  have := boolean_profile_gradient_tensorization U pos two 0 f h
  simpa [Subsingleton.elim _ x, sqrt_sq_eq_abs] using this
