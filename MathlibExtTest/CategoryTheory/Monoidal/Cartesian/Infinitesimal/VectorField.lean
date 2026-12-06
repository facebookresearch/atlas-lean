/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.VectorField
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
Consumer tests for the two adjoint presentations of vector fields and their representing object.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed PointedTangent

namespace PointedVectorFieldTest

noncomputable section

private def atFalse : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ false

/-- At `false` the field is stationary; at `true` it translates by its parameter. -/
private def field : FieldFamily atFalse ℕ ℕ :=
  ⟨↾fun (m, p) ↦ ↾fun d ↦ m + (if d then p else 0), by rfl⟩

example : (flowEquiv atFalse field).1 (7, (true, 3)) = 10 := by
  rw [flowEquiv_apply]
  rfl

example : (flowEquiv atFalse field).1 (7, (false, 3)) = 7 := by
  rw [flowEquiv_apply]
  rfl

private def otherFlow : FlowFamily atFalse ℕ ℕ :=
  ⟨↾fun (m, d, p) ↦ if d then m * p else m, by rfl⟩

example : flowEquiv atFalse ((flowEquiv atFalse).symm otherFlow) = otherFlow :=
  Equiv.apply_symm_apply _ _

example : (flowEquiv atFalse).symm (flowEquiv atFalse field) = field :=
  Equiv.symm_apply_apply _ _

private def otherTransformation : TransformationFamily atFalse ℕ ℕ :=
  ⟨↾fun (d, p) ↦ ↾fun m ↦ if d then p - m else m, by rfl⟩

example : transformationEquiv atFalse ((transformationEquiv atFalse).symm otherTransformation) =
    otherTransformation := Equiv.apply_symm_apply _ _

example : (transformationEquiv atFalse).symm (transformationEquiv atFalse field) = field :=
  Equiv.symm_apply_apply _ _

example : uncurry (transformationEquiv atFalse field).1 (7, (true, 3)) = 10 := by
  change uncurry (curry (flowEquiv atFalse field).1) (7, (true, 3)) = 10
  rw [uncurry_curry, flowEquiv_apply]
  rfl

private def sectionField : VectorField atFalse ℕ :=
  ⟨↾fun m ↦ ↾fun d ↦ if d then m + 2 else m, by rfl⟩

example : (fieldUnitEquiv atFalse ℕ).symm (fieldUnitEquiv atFalse ℕ sectionField) = sectionField :=
  Equiv.symm_apply_apply _ _

example : (fieldFlowEquiv atFalse ℕ sectionField).1 (5, true) = 7 := rfl

example : uncurry (fieldTransformationEquiv atFalse ℕ sectionField).1 (5, true) = 7 := rfl

example : (fieldTransformationEquiv atFalse ℕ).symm
    (fieldTransformationEquiv atFalse ℕ sectionField) = sectionField :=
  Equiv.symm_apply_apply _ _

private def twice : (ℕ : Type) ⟶ ℕ := ↾fun p ↦ 2 * p

example : (flowEquiv atFalse (field.reindex atFalse twice)).1 =
    (ℕ : Type) ◁ ((Bool : Type) ◁ twice) ≫ (flowEquiv atFalse field).1 :=
  flowEquiv_reindex atFalse twice field

example : (transformationEquiv atFalse (field.reindex atFalse twice)).1 =
    (Bool : Type) ◁ twice ≫ (transformationEquiv atFalse field).1 :=
  transformationEquiv_reindex atFalse twice field

example : (flowEquiv atFalse).symm
    ⟨(ℕ : Type) ◁ ((Bool : Type) ◁ twice) ≫ otherFlow.1, by rfl⟩ =
    ((flowEquiv atFalse).symm otherFlow).reindex atFalse twice :=
  flowEquiv_symm_reindex atFalse twice otherFlow

example : (transformationEquiv atFalse).symm
    ⟨(Bool : Type) ◁ twice ≫ otherTransformation.1, by rfl⟩ =
    ((transformationEquiv atFalse).symm otherTransformation).reindex atFalse twice :=
  transformationEquiv_symm_reindex atFalse twice otherTransformation

example : vectorFieldObjectEquiv atFalse ℕ ℕ
    ((vectorFieldObjectEquiv atFalse ℕ ℕ).symm field) = field := Equiv.apply_symm_apply _ _

example (q : (ℕ : Type) ⟶ vectorFieldObject atFalse ℕ) :
    (vectorFieldObjectEquiv atFalse ℕ ℕ).symm (vectorFieldObjectEquiv atFalse ℕ ℕ q) = q :=
  Equiv.symm_apply_apply _ _

example : (vectorFieldObjectEquiv atFalse ℕ ℕ).symm (field.reindex atFalse twice) =
    twice ≫ (vectorFieldObjectEquiv atFalse ℕ ℕ).symm field :=
  vectorFieldObjectEquiv_symm_natural atFalse ℕ twice field

end

end PointedVectorFieldTest
