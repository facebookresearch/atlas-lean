/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumTensorUnit
public import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Consumers of the relative tensor spectrum unit comparisons

The tests check naturality with independent scalar and algebra universes, and both unit
comparisons on a dual-number point with a varying, nonzero nilpotent value. Restriction to
the base inclusion reads a scalar, whereas the algebra inclusion reads the infinitesimal.
-/

@[expose] public section

noncomputable section

namespace WeilSpectrumTensorUnitTest

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite WeilSpectrum
open scoped CommRingObj RingObj TensorProduct

universe u v uₖ a

section Stage

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uₖ} [CommRing k]
  (scalars : k →+* (𝟙_ C ⟶ R)) (A : Type a) [CommRing A] [Algebra k A] {S T : C}

/-- The splitting route at the restricted stage agrees with restriction of the unitor route. -/
example (q : S ⟶ T) (p : PointHom scalars (k ⊗[k] A) T) :
    ((tensorPresheafIso scalars k A ≪≫ pointPairLeftUnitIso scalars A).hom.app (op S))
        ((presheaf scalars (k ⊗[k] A)).map q.op p) =
      ((presheaf scalars A ⋙ uliftFunctor.{uₖ}).map q.op)
        ((tensorLeftUnitPresheafIso scalars A).hom.app (op T) p) := by
  rw [tensorPresheafIso_leftUnit]
  rfl

/-- The point inserted by the inverse right pair projection is the represented scalar point. -/
example (p : PointHom scalars A T) :
    (pointPairRightUnitIso scalars A).inv.app (op T) (ULift.up p) =
      (p, (unitRepresentableBy scalars).homEquiv (toUnit T)) := rfl

end Stage

section DualNumbers

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev k₂ := ZMod 2
private abbrev D₂ := DualNumber k₂

private def scalars₂ : k₂ →+* (𝟙_ (Type 0) ⟶ D₂) where
  toFun a := TypeCat.ofHom (fun _ ↦ algebraMap k₂ D₂ a)
  map_one' := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_one (algebraMap k₂ D₂))
  map_zero' := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_zero (algebraMap k₂ D₂))
  map_add' a b := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_add (algebraMap k₂ D₂) a b)
  map_mul' a b := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_mul (algebraMap k₂ D₂) a b)

private def value : Bool ⟶ D₂ := TypeCat.ofHom (fun b ↦ if b then DualNumber.eps else 0)

private theorem value_sq : value * value = 0 := by
  apply ConcreteCategory.hom_ext
  intro b
  change value b * value b = 0
  cases b <;> simp [value]

private def point : PointHom scalars₂ D₂ Bool :=
  letI := PolynomialLocus.scalarAlgebra D₂ scalars₂ Bool
  DualNumber.lift (R := k₂) (A := k₂) (B := Bool ⟶ D₂)
    ⟨(Algebra.ofId k₂ (Bool ⟶ D₂), value), value_sq,
      fun a ↦ (Algebra.commutes a value).symm⟩

private theorem point_eps : point DualNumber.eps = value := by
  let := PolynomialLocus.scalarAlgebra D₂ scalars₂ Bool
  exact DualNumber.lift_apply_eps (R := k₂) (A := k₂) (B := Bool ⟶ D₂) _

private abbrev leftUnit := tensorLeftUnitPresheafIso scalars₂ D₂
private abbrev rightUnit := tensorRightUnitPresheafIso scalars₂ D₂
private abbrev leftPair := pointPairLeftUnitIso scalars₂ D₂
private abbrev rightPair := pointPairRightUnitIso scalars₂ D₂
private abbrev leftSplit := tensorPresheafIso scalars₂ k₂ D₂
private abbrev rightSplit := tensorPresheafIso scalars₂ D₂ k₂

private def leftPoint : PointHom scalars₂ (k₂ ⊗[k₂] D₂) Bool :=
  leftUnit.inv.app (op Bool) (ULift.up point)

private def rightPoint : PointHom scalars₂ (D₂ ⊗[k₂] k₂) Bool :=
  rightUnit.inv.app (op Bool) (ULift.up point)

/-- The two routes recover the arbitrary-stage map itself, with its original nilpotent value. -/
example : leftPair.hom.app (op Bool) (leftSplit.hom.app (op Bool) leftPoint) = ULift.up point ∧
    rightPair.hom.app (op Bool) (rightSplit.hom.app (op Bool) rightPoint) = ULift.up point := by
  constructor
  · have h := congrArg (fun i ↦ i.hom.app (op Bool) leftPoint)
      (tensorPresheafIso_leftUnit scalars₂ D₂)
    exact h.trans ((leftUnit.app (op Bool)).toEquiv.apply_symm_apply (ULift.up point))
  · have h := congrArg (fun i ↦ i.hom.app (op Bool) rightPoint)
      (tensorPresheafIso_rightUnit scalars₂ D₂)
    exact h.trans ((rightUnit.app (op Bool)).toEquiv.apply_symm_apply (ULift.up point))

/-- Both inverse splitting routes return the entire map obtained from the native unitor. -/
example :
    leftSplit.inv.app (op Bool) (leftPair.inv.app (op Bool) (ULift.up point)) = leftPoint ∧
    rightSplit.inv.app (op Bool) (rightPair.inv.app (op Bool) (ULift.up point)) = rightPoint := by
  constructor
  · exact congrArg (fun i ↦ i.inv.app (op Bool) (ULift.up point))
      (tensorPresheafIso_leftUnit scalars₂ D₂)
  · exact congrArg (fun i ↦ i.inv.app (op Bool) (ULift.up point))
      (tensorPresheafIso_rightUnit scalars₂ D₂)

/-- On the left tensor product, the scalar inclusion gives `1`, but the algebra inclusion
at `ε` gives the varying point: zero on `false`, and nonzero on `true`. -/
example :
    leftPoint (Algebra.TensorProduct.includeLeft (R := k₂) (S := k₂) (B := D₂) (1 : k₂)) true = 1 ∧
    leftPoint (Algebra.TensorProduct.includeRight (DualNumber.eps : D₂)) false = 0 ∧
    leftPoint (Algebra.TensorProduct.includeRight (DualNumber.eps : D₂)) true ≠ 0 := by
  have h : leftPoint (Algebra.TensorProduct.includeRight (DualNumber.eps : D₂)) = value := by
    change point ((Algebra.TensorProduct.lid k₂ D₂) (1 ⊗ₜ[k₂] DualNumber.eps)) = value
    rw [Algebra.TensorProduct.lid_tmul, one_smul, point_eps]
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : leftPoint
        (Algebra.TensorProduct.includeLeft (R := k₂) (S := k₂) (B := D₂) (1 : k₂)) = 1 := by
      rw [map_one, map_one]
    exact congrArg (fun x : Bool ⟶ D₂ ↦ x true) h₁
  · exact congrArg (fun x : Bool ⟶ D₂ ↦ x false) h
  · intro hz
    have hv := (congrArg (fun x : Bool ⟶ D₂ ↦ x true) h).symm.trans hz
    exact (one_ne_zero : (1 : k₂) ≠ 0) (congrArg TrivSqZeroExt.snd hv)

/-- With the base factor on the right, the left inclusion still reads the same
infinitesimal, and the other inclusion reads the scalar. -/
example : rightPoint
      (Algebra.TensorProduct.includeLeft (R := k₂) (S := k₂) (B := k₂) (DualNumber.eps : D₂)) =
      value ∧
    rightPoint (Algebra.TensorProduct.includeRight (1 : k₂)) = 1 := by
  constructor
  · change point ((Algebra.TensorProduct.rid k₂ k₂ D₂) (DualNumber.eps ⊗ₜ[k₂] 1)) = value
    rw [Algebra.TensorProduct.rid_tmul, one_smul, point_eps]
  · rw [map_one, map_one]

end DualNumbers

end WeilSpectrumTensorUnitTest
