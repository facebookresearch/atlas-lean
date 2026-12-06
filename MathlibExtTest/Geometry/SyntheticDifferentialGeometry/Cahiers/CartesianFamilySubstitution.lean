/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFamilySubstitution
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped DualNumber TensorProduct

noncomputable section

namespace CartesianFamilySubstitutionTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber (DualNumber ℝ)
private abbrev A := S ⊗[ℝ] W

private local instance : Semiring A :=
  Algebra.TensorProduct.instSemiring (R := ℝ) (A := ↥S) (B := W)

private local instance : Algebra ℝ A :=
  Algebra.TensorProduct.instAlgebra (R := ℝ) (A := ↥S) (B := W)

private abbrev scalarBasis := Module.Basis.singleton Unit ℝ
private abbrev basis := DualNumber.basisAlong (DualNumber.basisAlong scalarBasis)
private abbrev aug₁ := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)
private abbrev aug := DualNumber.augmentationAlong aug₁

private theorem hscalar : RingHom.ker (AlgHom.id ℝ ℝ).toRingHom ^ 1 = ⊥ := by
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private theorem horder : RingHom.ker aug.toRingHom ^ (2 + 1) = ⊥ :=
  DualNumber.ker_augmentationAlong_pow_succ aug₁ 2
    (DualNumber.ker_augmentationAlong_pow_succ _ 1 hscalar)

private theorem hlarger : RingHom.ker aug.toRingHom ^ (3 + 1) = ⊥ :=
  le_bot_iff.mp ((Ideal.pow_le_pow_right (show 2 + 1 ≤ 3 + 1 by decide)).trans horder.le)

private def δ : W := TrivSqZeroExt.inl (ε : DualNumber ℝ) + ε

private theorem aug_delta : aug δ = 0 := by
  simp [δ]

private theorem delta_squared_ne_zero : δ ^ 2 ≠ 0 := by
  intro h
  have h' := congrArg (fun z : W ↦ z.snd.snd) h
  norm_num [δ, pow_two, DualNumber.snd_mul] at h'

private abbrev xCoord : S := increment (0 : E) 0
private def shiftTuple : Fin 1 → A := fun _ ↦ xCoord ⊗ₜ[ℝ] (1 : W) + (1 : S) ⊗ₜ[ℝ] δ
private def squareTuple : Fin 1 → A :=
  fun _ ↦ (xCoord ^ 2) ⊗ₜ[ℝ] (1 : W) + (1 : S) ⊗ₜ[ℝ] δ

private def shiftFamily : A →ₐ[ℝ] A :=
  evaluateFamilyTensor (b := 1) (m := 1) (W := W) basis aug 2 horder shiftTuple

private def squareFamily : A →ₐ[ℝ] A :=
  evaluateFamilyTensor (b := 1) (m := 1) (W := W) basis aug 3 hlarger squareTuple

example (w : W) : shiftFamily ((1 : S) ⊗ₜ[ℝ] w) = (1 : S) ⊗ₜ[ℝ] w := by
  simp [shiftFamily]

section Composition

variable {C I : Type*} [CommRing C] [Algebra ℝ C] [Finite I]
variable (b : Module.Basis I ℝ C) (α : C →ₐ[ℝ] ℝ) (k l : ℕ)
variable (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥)
variable (hl : RingHom.ker α.toRingHom ^ (l + 1) = ⊥)

example (u v : Fin 1 → S ⊗[ℝ] C) :
    (evaluateFamilyTensor (b := 1) b α k hk u).comp (evaluateFamilyTensor b α l hl v) =
      evaluateFamilyTensor b α k hk (fun i ↦ evaluateFamilyTensor b α k hk u (v i)) :=
  evaluateFamilyTensor_comp b α k hk u b l hl v

example : evaluateFamilyTensor (b := 1) b α k hk
    (fun i : Fin 1 ↦ increment (0 : E) i ⊗ₜ[ℝ] (1 : C)) = AlgHom.id ℝ (S ⊗[ℝ] C) :=
  evaluateFamilyTensor_identity b α k hk

end Composition

-- Compute the composition through the two literal tensor factors and the algebra laws.
private theorem composite_coordinate :
    (shiftFamily.comp squareFamily) (xCoord ⊗ₜ[ℝ] (1 : W)) =
      shiftTuple 0 ^ 2 + (1 : S) ⊗ₜ[ℝ] δ := by
  change shiftFamily (squareFamily (xCoord ⊗ₜ[ℝ] (1 : W))) = _
  rw [show squareFamily (xCoord ⊗ₜ[ℝ] (1 : W)) = squareTuple 0 by
    simp [squareFamily, ← Algebra.TensorProduct.one_def]]
  unfold squareTuple shiftFamily
  simp only [map_add, evaluateFamilyTensor_tmul, map_pow, evaluateFamily_coordinate,
    map_one, one_mul, ← Algebra.TensorProduct.one_def, mul_one]

private theorem eval_shift (x : E) :
    S.tensorEval W x (shiftTuple 0) = algebraMap ℝ W (x 0) + δ := by
  have hx : xCoord.val x = x 0 := by change (x - 0) 0 = x 0; rw [sub_zero]
  simp only [shiftTuple, map_add, Subalgebra.tensorEval_tmul, hx, Subalgebra.coe_one, Pi.one_apply,
    one_smul, ← Algebra.algebraMap_eq_smul_one]

private theorem eval_composite (x : E) :
    S.tensorEval W x ((shiftFamily.comp squareFamily) (xCoord ⊗ₜ[ℝ] (1 : W))) =
      (algebraMap ℝ W (x 0) + δ) ^ 2 + δ := by
  rw [composite_coordinate, map_add, map_pow, eval_shift, Subalgebra.tensorEval_tmul]
  simp

-- The ordinary body is x ↦ x², independent of the nilpotent contribution.
example (x : E) :
    (familyAugmentation (W := W) aug 1 ((shiftFamily.comp squareFamily)
      (xCoord ⊗ₜ[ℝ] (1 : W)))).val x = (x 0) ^ 2 := by
  rw [familyAugmentation_apply, eval_composite]
  simp only [map_add, map_pow, AlgHom.commutes, aug_delta, add_zero]
  rfl

-- At the origin, subtracting the linear offset still leaves a nonzero quadratic term.
example : S.tensorEval W (0 : E) ((shiftFamily.comp squareFamily) (xCoord ⊗ₜ[ℝ] (1 : W))) - δ =
    δ ^ 2 ∧ δ ^ 2 ≠ 0 := by
  refine ⟨?_, delta_squared_ne_zero⟩
  rw [eval_composite]
  simp

end CartesianFamilySubstitutionTest
