/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.FredholmModule
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Concrete finite-dimensional and zero-space Fredholm cycles

The identity representation on the bounded operators of the scalar Hilbert space
has an unnormalized cycle `F = iI` with nonzero square and adjoint defects. Its
compactness follows from the actual finite-dimensional Hilbert space. An identity
odd cycle and the zero Hilbert-space even cycle exercise the forgetful maps.
-/

noncomputable section

namespace MathlibExtTest.FredholmModuleSmoke

private abbrev ScalarOperator := ℂ →L[ℂ] ℂ

private def imaginaryCycle : HilbertFredholmModule.Data ScalarOperator ℂ where
  representation := NonUnitalStarAlgHom.id ℂ ScalarOperator
  operator := Complex.I • (1 : ScalarOperator)

example : imaginaryCycle.representation (1 : ScalarOperator) 1 = 1 := by
  simp [imaginaryCycle]

example : imaginaryCycle.operator 1 = Complex.I := by
  simp [imaginaryCycle]

example : imaginaryCycle.squareDefect 1 = (-2 : ℂ) := by
  simp only [HilbertFredholmModule.Data.squareDefect, imaginaryCycle,
    sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_eq_mul,
    Complex.I_mul_I, mul_one]
  ring

example : imaginaryCycle.adjointDefect 1 = (2 : ℂ) * Complex.I := by
  dsimp only [HilbertFredholmModule.Data.adjointDefect, imaginaryCycle]
  rw [star_smul, star_one]
  simp only [sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
    Complex.star_def, Complex.conj_I, mul_one]
  ring

example : imaginaryCycle.squareDefect ≠ (0 : ScalarOperator) := by
  intro h
  have heval := congrArg (fun T : ScalarOperator => T (1 : ℂ)) h
  simp only [HilbertFredholmModule.Data.squareDefect, imaginaryCycle,
    sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_eq_mul,
    Complex.I_mul_I, mul_one, zero_apply] at heval
  norm_num at heval

example : imaginaryCycle.adjointDefect ≠ (0 : ScalarOperator) := by
  intro h
  have heval := congrArg (fun T : ScalarOperator => (T (1 : ℂ)).im) h
  simp [HilbertFredholmModule.Data.adjointDefect, imaginaryCycle] at heval

private theorem imaginaryCycle_right : imaginaryCycle.IsRightFredholm := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact isCompactOperator_of_locallyCompactSpace_rng (imaginaryCycle.commutator a)
  · intro a
    exact isCompactOperator_of_locallyCompactSpace_rng
      (imaginaryCycle.squareDefect * imaginaryCycle.representation a)
  · intro a
    exact isCompactOperator_of_locallyCompactSpace_rng
      (imaginaryCycle.adjointDefect * imaginaryCycle.representation a)

private def imaginaryModule : HilbertFredholmModule.Module ScalarOperator ℂ :=
  imaginaryCycle.toModule imaginaryCycle_right

example : imaginaryModule.operator = imaginaryCycle.operator := rfl

example : imaginaryModule.representation = imaginaryCycle.representation := rfl

example : imaginaryCycle.IsLeftFredholm :=
  imaginaryCycle.isRightFredholm_iff_isLeftFredholm.mp imaginaryCycle_right

example (a : ScalarOperator) :
    IsCompactOperator
      (imaginaryModule.representation a * imaginaryModule.toData.squareDefect) :=
  imaginaryModule.square_compact_left a

example (a : ScalarOperator) :
    IsCompactOperator
      (imaginaryModule.representation a * imaginaryModule.toData.adjointDefect) :=
  imaginaryModule.adjoint_compact_left a

private def identityOdd : HilbertFredholmModule.NormalizedOdd ScalarOperator ℂ where
  representation := NonUnitalStarAlgHom.id ℂ ScalarOperator
  operator := 1
  commutator_compact := by
    intro a
    exact isCompactOperator_of_locallyCompactSpace_rng _
  operator_selfAdjoint := star_one ScalarOperator
  operator_square := one_mul 1

example : identityOdd.toModule.operator 1 = 1 := by
  simp [HilbertFredholmModule.NormalizedOdd.toModule, identityOdd]

example : identityOdd.toModule.toData.IsLeftFredholm :=
  identityOdd.toModule.isLeftFredholm

private def zeroEven : HilbertFredholmModule.NormalizedEven ℂ PUnit where
  representation := 0
  operator := 0
  commutator_compact := by
    intro a
    exact isCompactOperator_of_locallyCompactSpace_rng _
  operator_selfAdjoint := star_zero (PUnit →L[ℂ] PUnit)
  operator_square := Subsingleton.elim _ _
  grading := 0
  grading_selfAdjoint := star_zero (PUnit →L[ℂ] PUnit)
  grading_square := Subsingleton.elim _ _
  representation_even := fun _ => Subsingleton.elim _ _
  operator_odd := Subsingleton.elim _ _

example : zeroEven.toModule.operator = 0 := rfl

example : zeroEven.toModule.toData.IsRightFredholm :=
  zeroEven.toModule.isRightFredholm

example : zeroEven.toModule.toData.IsLeftFredholm :=
  zeroEven.toModule.isLeftFredholm

end MathlibExtTest.FredholmModuleSmoke
