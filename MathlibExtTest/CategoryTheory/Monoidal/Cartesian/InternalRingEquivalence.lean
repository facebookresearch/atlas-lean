/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.InternalRingEquivalence
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Basis

/-! The carrier equivalence wraps matrix values in both directions. The unit adds two
wrappers and the counit removes them. Reindexing matrices distinguishes the two multiplication
orders and their images under the original matrix ring morphism. -/

noncomputable section

open CategoryTheory
open scoped RingObj

namespace InternalRingEquivalenceTests

private def wrappedType : Type ≌ Type where
  functor := uliftFunctor.{0, 0}
  inverse := uliftFunctor.{0, 0}
  unitIso := NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : X ↦ ULift.up (ULift.up x)
      inv := ↾fun x ↦ x.down.down
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun X ↦
    { hom := ↾fun x : ULift (ULift X) ↦ x.down.down
      inv := ↾fun x ↦ ULift.up (ULift.up x)
      hom_inv_id := rfl
      inv_hom_id := rfl }) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev R : RingObjCat Type := RingObjCat.mk (A : Type)
private abbrev e := wrappedType.internalRingEquivalence
private abbrev E01 : A := Matrix.single 0 1 1
private abbrev E10 : A := Matrix.single 1 0 1
private def swapIndices : A ≃+* A := Matrix.reindexRingEquiv ℤ (Equiv.swap 0 1)

private def swapRing : R ⟶ R where
  hom := ↾fun a ↦ swapIndices a
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_zero swapIndices
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ map_one swapIndices
      add_hom := ConcreteCategory.hom_ext _ _ fun p ↦ map_add swapIndices p.1 p.2
      mul_hom := ConcreteCategory.hom_ext _ _ fun p ↦ map_mul swapIndices p.1 p.2 }

private theorem prod01 : E01 * E10 = (Matrix.single 0 0 1 : A) := by
  rw [Matrix.single_mul_single_same, one_mul]

private theorem prod10 : E10 * E01 = (Matrix.single 1 1 1 : A) := by
  rw [Matrix.single_mul_single_same, one_mul]

private abbrev down (p : ULift A) : A := p.down
private abbrev down₂ (p : ULift (ULift A)) : A := p.down.down

example :
    down ((e.functor.map swapRing).hom (ULift.up (E01 * E10))) 0 0 = 0 ∧
      down ((e.functor.map swapRing).hom (ULift.up (E10 * E01))) 0 0 = 1 := by
  change (E01 * E10) 1 1 = 0 ∧ (E10 * E01) 1 1 = 1
  rw [prod01, prod10]
  decide

example :
    down ((e.inverse.map swapRing).hom (ULift.up (E01 * E10))) 1 1 = 1 ∧
      down ((e.inverse.map swapRing).hom (ULift.up (E10 * E01))) 1 1 = 0 := by
  change (E01 * E10) 0 0 = 1 ∧ (E10 * E01) 0 0 = 0
  rw [prod01, prod10]
  decide

example :
    down₂ ((e.unitIso.hom.app R).hom E01) 0 1 = 1 ∧
      ((e.counitIso.hom.app R).hom (ULift.up (ULift.up E10))) 1 0 = 1 := by
  change E01 0 1 = 1 ∧ E10 1 0 = 1
  decide

example :
    ((e.unitIso.inv.app R).hom (ULift.up (ULift.up E01))) 0 1 = 1 ∧
      down₂ ((e.counitIso.inv.app R).hom E10) 1 0 = 1 := by
  have unitRead : (e.unitIso.inv.app R).hom (ULift.up (ULift.up E01)) = E01 :=
    congrArg (fun f : R ⟶ R ↦ f.hom E01) (e.unitIso.hom_inv_id_app R)
  have counitRead :
      down₂ ((e.counitIso.inv.app R).hom E10) = E10 :=
    congrArg
      (fun f : (e.inverse ⋙ e.functor).obj R ⟶ (e.inverse ⋙ e.functor).obj R ↦
        down₂ (f.hom (ULift.up (ULift.up E10)))) (e.counitIso.hom_inv_id_app R)
  rw [unitRead, counitRead]
  decide

end InternalRingEquivalenceTests
