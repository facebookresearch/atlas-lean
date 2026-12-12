/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Data.ZMod.Basic

/-!
# Closed tensor modules with a higher coefficient universe

Scalars occupy universe zero and coefficient modules universe one.
The monoidal closed and colimit-preservation instances are exercised
over ZMod 2. Restriction from lifted integers retains unit seven,
tensor value six in both directions, and a nonidentity doubling map.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace UniverseTensorExactnessTests

open ModuleCat.UniverseScalarRestriction

example : Abelian (Modules.{0, 1} (ZMod 2)) := inferInstance
example : SymmetricCategory (Modules.{0, 1} (ZMod 2)) := inferInstance
example : MonoidalClosed (Modules.{0, 1} (ZMod 2)) := inferInstance

private abbrev T₂ : Modules.{0, 1} (ZMod 2) :=
  (toOriginal.{0, 1} (ZMod 2)).obj
    (ModuleCat.of (LiftedRing.{0, 1} (ZMod 2)) (LiftedRing.{0, 1} (ZMod 2)))

example : PreservesColimits (tensorLeft T₂) := inferInstance

private abbrev S := LiftedRing.{0, 1} ℤ
private abbrev M : ModuleCat.{1} S := ModuleCat.of S S
private abbrev M₀ : Modules.{0, 1} ℤ := (toOriginal.{0, 1} ℤ).obj M
private def a : M₀ := ⟨2⟩
private def b : M₀ := ⟨3⟩

private def down : M₀ →ₗ[ℤ] ℤ where
  toFun x := x.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def originalValue : (M₀ ⊗[ℤ] M₀) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map down down)

example : (unitIso.{0, 1} ℤ).hom (ULift.up (7 : ℤ)) = ULift.up (7 : ℤ) :=
  unitIso_hom_value ℤ (ULift.up 7)

example : ((TensorProduct.lid S S)
    ((tensorIso.{0, 1} ℤ M M).hom (a ⊗ₜ[ℤ] b))).down = 6 := by
  have ht : (tensorIso.{0, 1} ℤ M M).hom (a ⊗ₜ[ℤ] b) =
      (ULift.up (2 : ℤ) : S) ⊗ₜ[S] (ULift.up (3 : ℤ) : S) :=
    tensorIso_hom_tmul ℤ M M a b
  calc
    _ = ((TensorProduct.lid S S)
        ((ULift.up (2 : ℤ) : S) ⊗ₜ[S] (ULift.up (3 : ℤ) : S))).down :=
      congrArg (fun t : S ⊗[S] S => ((TensorProduct.lid S S) t).down) ht
    _ = 6 := by
      rw [TensorProduct.lid_tmul]
      rfl

example : originalValue
    ((tensorIso.{0, 1} ℤ M M).inv ((ULift.up (2 : ℤ)) ⊗ₜ[S] (ULift.up (3 : ℤ)))) = 6 := by
  have hi : (tensorIso.{0, 1} ℤ M M).inv
      ((ULift.up (2 : ℤ) : S) ⊗ₜ[S] (ULift.up (3 : ℤ) : S)) = a ⊗ₜ[ℤ] b :=
    tensorIso_inv_tmul ℤ M M (ULift.up 2) (ULift.up 3)
  have hv : originalValue (a ⊗ₜ[ℤ] b) = 6 := by
    change (TensorProduct.lid ℤ ℤ) (TensorProduct.map down down (a ⊗ₜ[ℤ] b)) = 6
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
    rfl
  exact (congrArg originalValue hi).trans hv

private def twice : M ⟶ M :=
  ModuleCat.ofHom ((ULift.up (2 : ℤ) : S) • (LinearMap.id : S →ₗ[S] S))

example : (toOriginal.{0, 1} ℤ).map twice a = (ULift.up (4 : ℤ) : M₀) := rfl

example :
    ((toOriginal.{0, 1} ℤ).map twice ⊗ₘ (toOriginal.{0, 1} ℤ).map (𝟙 M)) ≫
        (tensorIso.{0, 1} ℤ M M).hom =
      (tensorIso.{0, 1} ℤ M M).hom ≫ (toOriginal.{0, 1} ℤ).map (twice ⊗ₘ 𝟙 M) :=
  tensorIso_naturality ℤ twice (𝟙 M)

/- The higher coefficient universe also contains nonflat integral modules.
The colimit-preserving left tensor functor must not be mistaken for a functor
preserving injections: tensoring the injective doubling map kills a detected
nonzero tensor with a characteristic-two coefficient. -/

private abbrev Torsion := ULift.{1} (ZMod 2)

private def torsionLifted : ModuleCat.{1} S := by
  letI : Module S Torsion :=
    Module.compHom Torsion (ULift.ringEquiv : S ≃+* ℤ).toRingHom
  exact ModuleCat.of S Torsion

private abbrev T₀ : Modules.{0, 1} ℤ := (toOriginal.{0, 1} ℤ).obj torsionLifted
private def torsionOne : T₀ := ULift.up (1 : ZMod 2)
private def integerOne : M₀ := ULift.up (1 : ℤ)
private def torsionWord : T₀ ⊗[ℤ] M₀ := torsionOne ⊗ₜ[ℤ] integerOne

private def torsionDown : T₀ →ₗ[ℤ] ZMod 2 where
  toFun x := x.down
  map_add' _ _ := rfl
  map_smul' r x := by
    change (r • x.down : ZMod 2) = r • x.down
    rfl

private def torsionDetector : T₀ ⊗[ℤ] M₀ →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.rid ℤ (ZMod 2)).toLinearMap.comp (TensorProduct.map torsionDown down)

private lemma torsionDetector_word : torsionDetector torsionWord = 1 := by
  change (TensorProduct.rid ℤ (ZMod 2))
    (TensorProduct.map torsionDown down (torsionOne ⊗ₜ[ℤ] integerOne)) = 1
  rw [TensorProduct.map_tmul, TensorProduct.rid_tmul]
  change (1 : ℤ) • (1 : ZMod 2) = 1
  exact one_smul ℤ (1 : ZMod 2)

private lemma torsionWord_ne_zero : torsionWord ≠ 0 := by
  intro h
  have hd := congrArg torsionDetector h
  have hz : (1 : ZMod 2) = 0 :=
    torsionDetector_word.symm.trans (hd.trans torsionDetector.map_zero)
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

private lemma doubling_injective :
    Function.Injective ((toOriginal.{0, 1} ℤ).map twice).hom := by
  intro x y h
  apply ULift.ext
  have hd := congrArg (fun z : M₀ => z.down) h
  change (2 : ℤ) * x.down = 2 * y.down at hd
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hd

private lemma tensor_doubling_word :
    ((tensorLeft T₀).map ((toOriginal.{0, 1} ℤ).map twice)).hom torsionWord = 0 := by
  change (TensorProduct.map LinearMap.id ((toOriginal.{0, 1} ℤ).map twice).hom)
    (torsionOne ⊗ₜ[ℤ] integerOne) = 0
  rw [TensorProduct.map_tmul]
  change torsionOne ⊗ₜ[ℤ] (integerOne + integerOne) = 0
  rw [TensorProduct.tmul_add, ← TensorProduct.add_tmul]
  have ht : torsionOne + torsionOne = 0 := by
    apply ULift.ext
    change (1 + 1 : ZMod 2) = 0
    decide
  rw [ht, TensorProduct.zero_tmul]

example : PreservesColimits (tensorLeft T₀) := inferInstance

example : Function.Injective ((toOriginal.{0, 1} ℤ).map twice).hom := doubling_injective

example : torsionWord ≠ 0 := torsionWord_ne_zero

example :
    ((tensorLeft T₀).map ((toOriginal.{0, 1} ℤ).map twice)).hom torsionWord = 0 :=
  tensor_doubling_word

example : ¬ Function.Injective
    ((tensorLeft T₀).map ((toOriginal.{0, 1} ℤ).map twice)).hom := by
  intro hinj
  have hzero :=
    ((tensorLeft T₀).map ((toOriginal.{0, 1} ℤ).map twice)).hom.map_zero
  exact torsionWord_ne_zero (hinj (tensor_doubling_word.trans hzero.symm))

end UniverseTensorExactnessTests
