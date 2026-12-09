/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumCoordinateSquare
meta import Mathlib.Tactic.Ring

/-!
In the rational coordinatewise square-zero quotient, the sum of the two
independent generator residues has nonzero square. Thus no algebra endomorphism
can send the first residue to the sum, regardless of the image of the second.
-/

noncomputable section

open CategoryTheory WeilSpectrum

namespace WeilSpectrumCoordinateSquareMixingTest

private abbrev Q := CoordinateSquareAlgebra ℚ (Fin 2)
private abbrev gen := coordinateSquareGenerator ℚ (Fin 2)
private abbrev Inner := DualNumber ℚ
private abbrev R := DualNumber Inner

private def leftDirection : R := TrivSqZeroExt.inl (DualNumber.eps : Inner)
private def rightDirection : R := TrivSqZeroExt.inr (1 : Inner)

private theorem left_sq : leftDirection * leftDirection = 0 := by
  rw [leftDirection, TrivSqZeroExt.inl_mul_inl, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]

private theorem right_sq : rightDirection * rightDirection = 0 :=
  TrivSqZeroExt.inr_mul_inr Inner _ _

private def values (i : Fin 2) : R := if i = 0 then leftDirection else rightDirection

private theorem values_sq (i : Fin 2) : values i * values i = 0 := by
  by_cases h : i = 0
  · simpa only [values, ite_eq_left h] using left_sq
  · simpa only [values, ite_eq_right h] using right_sq

private def witness : Q →ₐ[ℚ] R := evalSquare values values_sq

private theorem first_image : witness (gen 0) = leftDirection := by
  exact (evalSquare_generator values values_sq 0).trans (ite_eq_left rfl)

private theorem second_image : witness (gen 1) = rightDirection := by
  exact (evalSquare_generator values values_sq 1).trans (ite_eq_right (by decide))

private theorem mixed_image : witness (gen 0 * gen 1) =
    TrivSqZeroExt.inr (DualNumber.eps : Inner) := by
  rw [map_mul, first_image, second_image, leftDirection, rightDirection,
    TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]

private def mixedCoefficient (z : R) : ℚ := TrivSqZeroExt.snd (TrivSqZeroExt.snd z)

example : mixedCoefficient (witness (gen 0 * gen 1)) = 1 := by
  rw [mixed_image]
  rfl

private theorem mixed_nonzero : gen 0 * gen 1 ≠ 0 := by
  intro h
  have hr := congrArg witness h
  rw [mixed_image, map_zero] at hr
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg mixedCoefficient hr)

private theorem sum_square : (gen 0 + gen 1) ^ 2 = 2 * (gen 0 * gen 1) := by
  calc
    _ = gen 0 ^ 2 + gen 1 ^ 2 + 2 * (gen 0 * gen 1) := by ring
    _ = _ := by
      rw [show gen 0 ^ 2 = 0 from generator_sq ℚ (Fin 2) 0,
        show gen 1 ^ 2 = 0 from generator_sq ℚ (Fin 2) 1, zero_add, zero_add]

private theorem square_read : mixedCoefficient (witness ((gen 0 + gen 1) ^ 2)) = 2 := by
  rw [sum_square, map_mul, map_ofNat, mixed_image]
  change mixedCoefficient (TrivSqZeroExt.inl (2 : Inner) *
    TrivSqZeroExt.inr (DualNumber.eps : Inner)) = 2
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
  change (TrivSqZeroExt.snd
    ((TrivSqZeroExt.inl (2 : ℚ) : Inner) * TrivSqZeroExt.inr (1 : ℚ))) = 2
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one, TrivSqZeroExt.snd_inr]

example : gen 0 * gen 1 ≠ 0 ∧ mixedCoefficient (witness ((gen 0 + gen 1) ^ 2)) = 2 :=
  ⟨mixed_nonzero, square_read⟩

/-- The first prescribed image already prevents an algebra endomorphism of the quotient. -/
example : ¬ ∃ f : Q →ₐ[ℚ] Q, f (gen 0) = gen 0 + gen 1 := by
  rintro ⟨f, h⟩
  have hz : (gen 0 + gen 1) ^ 2 = 0 := by
    rw [← h, ← map_pow, show gen 0 ^ 2 = 0 from generator_sq ℚ (Fin 2) 0, map_zero]
  have hread := congrArg (fun z : Q ↦ mixedCoefficient (witness z)) hz
  rw [square_read, map_zero] at hread
  exact (by decide : (2 : ℚ) ≠ 0) hread

end WeilSpectrumCoordinateSquareMixingTest
