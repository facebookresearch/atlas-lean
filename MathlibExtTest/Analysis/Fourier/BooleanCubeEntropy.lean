/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.BooleanCubeEntropy
import Mathlib.Tactic.NormNum

/-! # Small Boolean spectra and their Fourier entropies -/

namespace BooleanCubeEntropyTest

open BooleanCube
open scoped BigOperators

-- Dimension zero has one input and one coordinate subset, hence zero entropy.
example : fourierEntropy (fun _ : BoolCube 0 => true) = 0 := by
  have hchar : cubeVal ∘ (fun _ : BoolCube 0 => true) = cubeChi 0 ∅ := by
    funext x
    simp [Function.comp_def, cubeVal, cubeChi]
  rw [fourierEntropy_eq_sum]
  apply Finset.sum_eq_zero
  intro S _
  rw [hchar, boolFourierCoeff_cubeChi]
  by_cases hS : (∅ : Finset (Fin 0)) = S <;> simp [hS, Real.logb]

private def coordinate (x : BoolCube 1) : Bool := x 0

-- The empty-set coefficient of a single coordinate has zero mass.
example : spectralSample coordinate ∅ = 0 := by
  have hchar : cubeVal ∘ coordinate = cubeChi 1 {0} := by
    funext x
    simp [coordinate, cubeChi]
  rw [spectralSample_apply, hchar, boolFourierCoeff_cubeChi]
  simp [show ({0} : Finset (Fin 1)) ≠ ∅ by decide]

-- A single character concentrates all mass at its support and has zero entropy.
example : fourierEntropy coordinate = 0 := by
  have hchar : cubeVal ∘ coordinate = cubeChi 1 {0} := by
    funext x
    simp [coordinate, cubeChi]
  have h : spectralSample coordinate = PMF.pure {0} := by
    ext S
    rw [spectralSample_apply, hchar, boolFourierCoeff_cubeChi, PMF.pure_apply]
    by_cases hS : S = {0} <;> simp [hS, eq_comm]
  rw [fourierEntropy, h, InformationTheory.shannonEntropy_pure]

private def and₂ (x : BoolCube 2) : Bool := x 0 && x 1

private noncomputable def coeff₂ (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then -1 / 2 else 1 / 2

private theorem and₂_expansion :
    cubeVal ∘ and₂ = fun x => ∑ S : Finset (Fin 2), coeff₂ S * cubeChi 2 S x := by
  funext x
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  cases h₀ : x 0 <;> cases h₁ : x 1 <;>
    norm_num [and₂, coeff₂, cubeChi, cubeVal, h₀, h₁,
      Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))]

-- AND on two coordinates has four atoms of mass 1/4, so its entropy is two bits.
example : fourierEntropy and₂ = 2 := by
  have hsq (S : Finset (Fin 2)) : boolFourierCoeff 2 (cubeVal ∘ and₂) S ^ 2 = 1 / 4 := by
    rw [and₂_expansion, boolFourierCoeff_sum_mul_cubeChi]
    by_cases hS : S = ∅ <;> norm_num [coeff₂, hS]
  have hlog : Real.logb 2 (1 / (1 / 4 : ℝ)) = 2 := by
    rw [show (1 / (1 / 4 : ℝ)) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two] <;> norm_num
  rw [fourierEntropy_eq_sum]
  simp only [hsq, hlog, Finset.sum_const, Finset.card_univ,
    show Fintype.card (Finset (Fin 2)) = 4 by decide, nsmul_eq_mul] <;> norm_num

end BooleanCubeEntropyTest
