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

private theorem compare_on_tensor {C I : Type*} [CommRing C] [Algebra ℝ C] [Finite I]
    (b : Module.Basis I ℝ C) (α : C →ₐ[ℝ] ℝ)
    (hk : RingHom.ker α.toRingHom ^ (2 + 1) = ⊥)
    (hl : RingHom.ker α.toRingHom ^ (3 + 1) = ⊥)
    (u v : Fin 1 → S ⊗[ℝ] C) (z : S ⊗[ℝ] C) :
    (evaluateFamilyTensor (b := 1) b α 2 hk u).comp (evaluateFamilyTensor b α 3 hl v) z =
      evaluateFamilyTensor b α 2 hk (fun i ↦ evaluateFamilyTensor b α 2 hk u (v i)) z :=
  AlgHom.congr_fun (evaluateFamilyTensor_comp b α 2 hk u b 3 hl v) z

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

private def substitutedTuple : Fin 1 → A := fun i ↦ shiftFamily (squareTuple i)

private def substitutedFamily : A →ₐ[ℝ] A :=
  evaluateFamilyTensor (b := 1) (m := 1) (W := W) basis aug 2 horder substitutedTuple

private def coefficient : W := ε

private theorem coefficient_not_unit : ¬ IsUnit coefficient := by
  intro h
  have hzero : IsUnit (0 : ℝ) := by
    simpa [coefficient] using h.map aug.toMonoidHom
  exact not_isUnit_zero hzero

private def input : A := xCoord ⊗ₜ[ℝ] coefficient

-- Read the composite using multiplicativity and the two restrictions to tensor factors.
private theorem eval_composite_input (x : E) :
    S.tensorEval W x ((shiftFamily.comp squareFamily) input) =
      ((algebraMap ℝ W (x 0) + δ) ^ 2 + δ) * coefficient := by
  have hp : input = (xCoord ⊗ₜ[ℝ] (1 : W)) * ((1 : S) ⊗ₜ[ℝ] coefficient) := by
    simp [input, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hp, map_mul, map_mul, eval_composite]
  have hfixed : (shiftFamily.comp squareFamily) ((1 : S) ⊗ₜ[ℝ] coefficient) =
      (1 : S) ⊗ₜ[ℝ] coefficient := by
    simp [shiftFamily, squareFamily]
  rw [hfixed, Subalgebra.tensorEval_tmul]
  simp

-- Read the substituted Taylor map directly from its coordinate tuple, not from the composite.
private theorem eval_substituted_input (x : E) :
    S.tensorEval W x (substitutedFamily input) =
      ((algebraMap ℝ W (x 0) + δ) ^ 2 + δ) * coefficient := by
  unfold substitutedFamily input
  rw [evaluateFamilyTensor_tmul, evaluateFamily_coordinate, map_mul, Subalgebra.tensorEval_tmul]
  have htuple : substitutedTuple 0 = shiftTuple 0 ^ 2 + (1 : S) ⊗ₜ[ℝ] δ := by
    unfold substitutedTuple squareTuple shiftFamily
    simp only [map_add, evaluateFamilyTensor_tmul, map_pow, evaluateFamily_coordinate,
      map_one, one_mul, ← Algebra.TensorProduct.one_def, mul_one]
  rw [htuple, map_add, map_pow, eval_shift, Subalgebra.tensorEval_tmul]
  simp

-- At parameter 1 the mixed coefficient is 3 on both paths. Without the first offset it is 1.
private def parameterOne : E := EuclideanSpace.single 0 1

private theorem mixed_value :
    ((((algebraMap ℝ W (parameterOne 0) + δ) ^ 2 + δ) * coefficient).snd).snd = 3 := by
  have h : parameterOne 0 = 1 := by simp [parameterOne]
  rw [h, map_one]
  norm_num [δ, coefficient, pow_two, DualNumber.snd_mul]

private theorem mixed_value_without_shift :
    (((1 + δ) * coefficient).snd).snd = 1 := by
  norm_num [δ, coefficient, DualNumber.snd_mul]

set_option maxHeartbeats 1000000 in
example : (shiftFamily.comp squareFamily) input = substitutedFamily input ∧
    ¬ IsUnit coefficient ∧
    (S.tensorEval W parameterOne ((shiftFamily.comp squareFamily) input)).snd.snd = 3 ∧
    (S.tensorEval W parameterOne (substitutedFamily input)).snd.snd = 3 ∧
    S.tensorEval W parameterOne (substitutedFamily input) ≠ (1 + δ) * coefficient := by
  have hinput : (shiftFamily.comp squareFamily) input = substitutedFamily input :=
    @compare_on_tensor W ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) inferInstance inferInstance
      inferInstance basis aug horder hlarger shiftTuple squareTuple input
  refine ⟨hinput, coefficient_not_unit, ?_, ?_, ?_⟩
  · rw [eval_composite_input, mixed_value]
  · rw [eval_substituted_input, mixed_value]
  · intro h
    have hm := congrArg (fun z : W ↦ z.snd.snd) h
    rw [eval_substituted_input, mixed_value, mixed_value_without_shift] at hm
    norm_num at hm

end CartesianFamilySubstitutionTest
