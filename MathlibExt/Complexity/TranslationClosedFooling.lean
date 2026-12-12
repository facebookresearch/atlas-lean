/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private theorem mean_convolution_test {n : ℕ} (p q f : BoolCube n → ℝ) :
    (𝔼 x, boolConv p q x * f x) = 𝔼 y, q y * 𝔼 x, p x * f (cubeMul x y) := by
  rw [boolConv_comm]
  simp_rw [boolConv, expect_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  rw [mul_expect]
  have h := expect_comp_cubeMul (fun z => q y * p z * f (cubeMul z y)) y
  simp only [cubeMul_cubeMul_self] at h
  simpa only [mul_assoc] using h

/-- **Adding independent noise preserves fooling for translation-closed tests.** Suppose a
probability density $p$ estimates the uniform mean of every real test in a translation-closed
class on the Boolean cube to within $\varepsilon$. For every other probability density $q$, the
convolution $p*q$ is a probability density and has the same error guarantee on the class.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 6.29, p. 167, asks whether adding independent noise to a fooling
density preserves its tolerance for every translation-closed class. The convolution
normalization and unchanged error bound are proved here. -/
theorem convolution_fools_translates {n : ℕ} (C : Set (BoolCube n → ℝ)) (p q : BoolCube n → ℝ)
    (hC : ∀ f ∈ C, ∀ y, (fun x => f (cubeMul x y)) ∈ C)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (mp : (𝔼 x, p x) = 1) (mq : (𝔼 x, q x) = 1)
    {ε : ℝ} (good : ∀ f ∈ C, |(𝔼 x, p x * f x) - 𝔼 x, f x| ≤ ε) :
    (∀ x, 0 ≤ boolConv p q x) ∧ (𝔼 x, boolConv p q x) = 1 ∧
      ∀ f ∈ C, |(𝔼 x, boolConv p q x * f x) - 𝔼 x, f x| ≤ ε := by
  refine ⟨fun x => expect_nonneg fun y _ => mul_nonneg (hp y) (hq _), ?_, ?_⟩
  · rw [expect_eq_boolFourierCoeff_empty, boolFourierCoeff_boolConv,
      ← expect_eq_boolFourierCoeff_empty, ← expect_eq_boolFourierCoeff_empty, mp, mq, mul_one]
  · intro f hf
    let m := 𝔼 x, f x
    let err (y : BoolCube n) := (𝔼 x, p x * f (cubeMul x y)) - m
    have h (y) : |err y| ≤ ε := by
      simpa only [expect_comp_cubeMul, err, m] using good _ (hC f hf y)
    have e : (𝔼 x, boolConv p q x * f x) - m = 𝔼 y, q y * err y := by
      simp_rw [err, mul_sub, expect_sub_distrib, ← expect_mul]
      rw [mean_convolution_test, mq, one_mul]
    change |(𝔼 x, boolConv p q x * f x) - m| ≤ ε
    rw [e]
    calc _ ≤ 𝔼 y, |q y * err y| := abs_expect_le univ _
      _ ≤ 𝔼 y, q y * ε := expect_le_expect fun y _ => by
        rw [abs_mul, abs_of_nonneg (hq y)]; exact mul_le_mul_of_nonneg_left (h y) (hq y)
      _ = ε := by rw [← expect_mul, mq, one_mul]

end BooleanCube
