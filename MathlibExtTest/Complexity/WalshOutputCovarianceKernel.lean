/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshOutputCovarianceKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {I : Type*} [Fintype I] (f : I → BoolCube n → ℝ) (v : I → ℝ)
    (h : ∀ S : Finset (Fin n), S.Nonempty → (∑ i, v i * boolFourierCoeff n (f i) S) = 0) :
    ∃ c : ℝ, ∀ x, (∑ i, v i * f i x) = c := by
  have b := walsh_output_covariance_kernel f v
  exact b.2.2.2.mp (b.2.2.1.mpr h)

private lemma univ_cube_one : (univ : Finset (BoolCube 1)) = {![false], ![true]} := by decide
private lemma freqs_one : (univ : Finset (Finset (Fin 1))).erase ∅ = {{0}} := by decide
private lemma freqs_zero : (univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by decide

/-- The one-bit table `f = (3 + 2χ, 5 - χ)`. -/
private def g : Fin 2 → BoolCube 1 → ℝ :=
  ![fun x => 3 + 2 * cubeVal (x 0), fun x => 5 - cubeVal (x 0)]

private lemma coeff_g0 : boolFourierCoeff 1 (g 0) {0} = 2 := by
  simp [g, boolFourierCoeff, cubeChi, univ_cube_one]

private lemma coeff_g1 : boolFourierCoeff 1 (g 1) {0} = -1 := by
  simp [g, boolFourierCoeff, cubeChi, univ_cube_one]; norm_num

/-- Its covariance matrix is `[[4, -2], [-2, 1]]`. -/
example : (𝔼 x, g 0 x * g 0 x) - (𝔼 x, g 0 x) * (𝔼 x, g 0 x) = 4 ∧
    (𝔼 x, g 0 x * g 1 x) - (𝔼 x, g 0 x) * (𝔼 x, g 1 x) = -2 ∧
    (𝔼 x, g 1 x * g 1 x) - (𝔼 x, g 1 x) * (𝔼 x, g 1 x) = 1 := by
  have h := (walsh_output_covariance_kernel g (fun _ => 0)).1
  refine ⟨?_, ?_, ?_⟩
  · refine (h 0 0).trans ?_; rw [freqs_one, sum_singleton]; simp only [coeff_g0]; norm_num
  · refine (h 0 1).trans ?_; rw [freqs_one, sum_singleton]; simp only [coeff_g0, coeff_g1]; norm_num
  · refine (h 1 1).trans ?_; rw [freqs_one, sum_singleton]; simp only [coeff_g1]; norm_num

/-- The contrast `(1, 2)` is the constant `13`, so its quadratic form is `0`. -/
example : (∑ i, ∑ j, (![1, 2] : Fin 2 → ℝ) i * (![1, 2] : Fin 2 → ℝ) j *
    ((𝔼 x, g i x * g j x) - (𝔼 x, g i x) * (𝔼 x, g j x))) = 0 := by
  refine (walsh_output_covariance_kernel g ![1, 2]).2.2.2.mpr ⟨13, fun x => ?_⟩
  simp [g, Fin.sum_univ_two]; ring

/-- The contrast `(1, 0)` has quadratic form `4`. -/
example : (∑ i, ∑ j, (![1, 0] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) j *
    ((𝔼 x, g i x * g j x) - (𝔼 x, g i x) * (𝔼 x, g j x))) = 4 := by
  refine (walsh_output_covariance_kernel g ![1, 0]).2.1.trans ?_
  rw [freqs_one, sum_singleton]
  simp [Fin.sum_univ_two, coeff_g0]; norm_num

/-- On the zero-dimensional cube there is no nonempty frequency, so every covariance is `0`. -/
example {I : Type*} [Fintype I] (f : I → BoolCube 0 → ℝ) (i j : I) :
    (𝔼 x, f i x * f j x) - (𝔼 x, f i x) * (𝔼 x, f j x) = 0 := by
  refine ((walsh_output_covariance_kernel f (fun _ => 0)).1 i j).trans ?_
  rw [freqs_zero, sum_empty]
