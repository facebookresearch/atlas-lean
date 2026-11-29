/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.ComonObjEpi
public import MathlibExt.CategoryTheory.Monoidal.ComonObjIsoMap
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Comonoid transport through a signed module isomorphism

The unit comonoid on ℤ is transported to ULift ℤ by n ↦ up(-n).
The transported counit and comultiplication each have coordinate minus
one on up(1). Descent through the same nonidentity epimorphism recovers
the actual transported maps and their comonoid laws.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComonObj

namespace ComonObjTransportTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev X : C := 𝟙_ C
private abbrev Y : C := ModuleCat.of ℤ (ULift.{0} ℤ)

private instance : ComonObj X := ComonObj.instTensorUnit C

private def signedLift : ℤ ≃ₗ[ℤ] ULift.{0} ℤ :=
  (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).trans
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm

private def e : X ≅ Y := signedLift.toModuleIso
private def transported : ComonObj Y := ComonObj.ofIso e
private instance : ComonObj Y := transported

private lemma forward (r : ℤ) : e.hom.hom r = ULift.up (-r) := rfl
private lemma inverse (r : ULift.{0} ℤ) : e.inv.hom r = -r.down := rfl

private lemma unitComul (r : ℤ) :
    (ComonObj.comul (X := X)).hom r = (1 : ℤ) ⊗ₜ[ℤ] r := rfl

private lemma tensorForward (a b : ℤ) :
    (e.hom ⊗ₘ e.hom).hom (a ⊗ₜ[ℤ] b) =
      (ULift.up (-a) : Y) ⊗ₜ[ℤ] (ULift.up (-b) : Y) := rfl

private def tensorValue : (Y ⊗[ℤ] Y) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap)

private def epiTransport : ComonObj Y :=
  ComonObj.ofEpi e.hom (ComonObj.comul (X := Y)) (ComonObj.counit (X := Y))
    (by
      change e.hom ≫ (e.inv ≫ ComonObj.comul (X := X) ≫ (e.hom ⊗ₘ e.hom)) =
        ComonObj.comul (X := X) ≫ (e.hom ⊗ₘ e.hom)
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
    (by
      change e.hom ≫ (e.inv ≫ ComonObj.counit (X := X)) = ComonObj.counit (X := X)
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp])

example : e.hom.hom 1 = (ULift.up (-1 : ℤ) : Y) := forward 1

example : IsComonHom e.hom := ComonObj.isComonHom_ofIso e

example : e.inv.hom (ULift.up (1 : ℤ)) = -1 := inverse (ULift.up 1)

example : (ComonObj.counit (X := Y)).hom (ULift.up (1 : ℤ)) = -1 := by
  change e.inv.hom (ULift.up (1 : ℤ)) = -1
  exact inverse (ULift.up 1)

example : tensorValue ((ComonObj.comul (X := Y)).hom (ULift.up (1 : ℤ))) = -1 := by
  change tensorValue ((e.hom ⊗ₘ e.hom).hom
    ((ComonObj.comul (X := X)).hom (e.inv.hom (ULift.up (1 : ℤ))))) = -1
  rw [inverse, unitComul, tensorForward]
  change (TensorProduct.lid ℤ ℤ)
    (TensorProduct.map (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap
        ((ULift.up (-1 : ℤ) : Y) ⊗ₜ[ℤ] (ULift.up (1 : ℤ) : Y))) = -1
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

example : epiTransport.counit.hom (ULift.up (1 : ℤ)) = -1 := by
  change e.inv.hom (ULift.up (1 : ℤ)) = -1
  exact inverse (ULift.up 1)

example : epiTransport = transported := rfl

end ComonObjTransportTests
