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

end UniverseTensorExactnessTests
