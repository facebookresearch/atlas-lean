/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LeastNormMatrixLifts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for fixed-output minimality and distinct optimal outputs -/

open Matrix Matrix.LeastNormLift Matrix.LeastNormLift.CarereLie
open scoped Matrix.Norms.Frobenius

namespace CL.Examples

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

-- Use the same singular projection on both sides. Right multiplication hides the extra entry.
private def axis₁ : M2 := !![1, 0; 0, 0]
private def padded : M2 := !![1, 1; 0, 0]

private lemma singular_fixed_fibre :
    let P := axis₁
    let X₀ := P.moorePenrose * P * P.moorePenrose
    P.det = 0 ∧ X₀ = P ∧ P * X₀ * P = P ∧ P * padded * P = P ∧ padded ≠ X₀ ∧
      ‖padded‖ ^ 2 = ‖X₀‖ ^ 2 + ‖padded - X₀‖ ^ 2 ∧ ‖X₀‖ < ‖padded‖ := by
  dsimp only
  have hi : axis₁ * axis₁ = axis₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis₁, mul_apply, Fin.sum_univ_two]
  have ht : axis₁ᵀ = axis₁ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hp : IsMoorePenroseInverse axis₁ axis₁ := by simp [IsMoorePenroseInverse, hi, ht]
  have hx : axis₁ * padded * axis₁ = axis₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis₁, padded, mul_apply, Fin.sum_univ_two]
  have hn : padded ≠ axis₁ := by
    intro h
    have := congrArg (fun A : M2 => A 0 1) h
    norm_num [padded, axis₁] at this
  have h := unique_least_lift axis₁ axis₁ axis₁ ⟨padded, hx⟩
  obtain ⟨hfit, hfibre⟩ := h
  obtain ⟨hs, hle, heq⟩ := hfibre padded hx
  have hcanon : axis₁.moorePenrose * axis₁ * axis₁.moorePenrose = axis₁ := by
    rw [← hp.eq_moorePenrose, hi, hi]
  have hne : padded ≠ axis₁.moorePenrose * axis₁ * axis₁.moorePenrose := by rwa [hcanon]
  exact ⟨by norm_num [axis₁, det_fin_two], hcanon, hfit, hx, hne, hs,
    hle.lt_of_ne (fun e => hne (heq.mp e.symm))⟩

private def axis₂ : M2 := !![0, 0; 0, 1]

private noncomputable def canonical (Y : M2) : M3 :=
  observation.moorePenrose * Y * observationᵀ.moorePenrose

private noncomputable def fitted (X : M3) : M2 := observation * X * observationᵀ

-- Each named matrix is tested as the actual fitted output of its own canonical minimizer.
private def Fits (Y : M2) (s : ℝ) : Prop :=
  IsOptimal (canonical Y) ∧ fitted (canonical Y) = Y ∧ ‖1 - fitted (canonical Y)‖ = 1 ∧
    ‖canonical Y‖ = s

private lemma fits_of_direction (z : Fin 2 → ℝ) (Y : M2) (s : ℝ)
    (hu : z 0 ^ 2 + z 1 ^ 2 = 1) (hy : vecMulVec z z = Y) (hs : 1 + 3 * z 1 ^ 2 = s) :
    Fits Y s := by
  subst Y
  obtain ⟨hopt, hfit⟩ := optimal_outputs.2.2 z hu
  obtain ⟨hcanon, hnorm⟩ := least_lift_norms.1 z hu
  rw [← hcanon] at hopt hfit
  exact ⟨hopt, hfit, ((optimal_outputs.1 _).mp hopt).2, hnorm.trans hs⟩

private lemma first_axis : Fits axis₁ 1 := by
  apply fits_of_direction ![1, 0] _ _ (by norm_num) _ (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis₁, vecMulVec_apply]

private lemma second_axis : Fits axis₂ 4 := by
  apply fits_of_direction ![0, 1] _ _ (by norm_num) _ (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [axis₂, vecMulVec_apply]

private lemma mixed_direction : Fits !![9 / 25, 12 / 25; 12 / 25, 16 / 25] (73 / 25) := by
  apply fits_of_direction ![3 / 5, 4 / 5] _ _ (by norm_num) _ (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply]

-- This trace-one, rank-one output is not symmetric and hence cannot be an optimal fit.
private lemma padded_not_optimal_output : ¬ ∃ X : M3, IsOptimal X ∧ fitted X = padded := by
  intro h
  obtain ⟨z, _, hz⟩ := (optimal_outputs.2.1 padded).mp h
  have h01 := congrArg (fun A : M2 => A 0 1) hz
  have h10 := congrArg (fun A : M2 => A 1 0) hz
  change (1 : ℝ) = z 0 * z 1 at h01
  change (0 : ℝ) = z 1 * z 0 at h10
  exact one_ne_zero (h01.trans ((mul_comm _ _).trans h10.symm))

-- The interval bounds only the canonical lift, not arbitrary parameters with optimal output.
private lemma five_not_canonical_norm :
    ¬ ∃ X : M3, IsOptimal X ∧ ‖canonical (fitted X)‖ = 5 := by
  intro h
  have hmem : (5 : ℝ) ∈ Set.Icc 1 4 := least_lift_norms.2 ▸ h
  norm_num at hmem

-- The second lift minimizes the residual, but the first minimizes it with a smaller norm.
private lemma second_axis_not_globally_least :
    IsOptimal (canonical axis₂) ∧ ¬ ∀ X : M3, IsOptimal X → ‖canonical axis₂‖ ≤ ‖X‖ := by
  refine ⟨second_axis.1, fun h => ?_⟩
  have hle := h (canonical axis₁) first_axis.1
  rw [second_axis.2.2.2, first_axis.2.2.2] at hle
  norm_num at hle

end CL.Examples
