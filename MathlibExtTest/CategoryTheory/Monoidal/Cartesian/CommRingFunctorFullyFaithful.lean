/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.CommRingFunctorFullyFaithful
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic

/-! Constant cospans give a fully faithful transport, but cospans with unequal vertex
cardinalities do not belong to its essential image. The preimage and forward transport
read different projections of a product of commutative residue rings. -/

noncomputable section

open CategoryTheory Functor Limits

namespace CommRingFunctorFullyFaithfulTests

private abbrev J := WalkingCospan
private abbrev F : Type ⥤ (J ⥤ Type) := Functor.const J
private local instance : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private def carrierFF : F.FullyFaithful where
  preimage f := f.app WalkingCospan.one
  map_preimage f := NatTrans.ext (funext (nat_trans_from_is_connected f WalkingCospan.one))
  preimage_map _ := rfl

private def unequalVertices : J ⥤ Type := cospan (↾fun _ : PUnit ↦ false) (𝟙 Bool)

example (X : Type) : IsEmpty (F.obj X ≅ unequalVertices) := ⟨fun e ↦ by
  have injective := ((isIso_iff_bijective (e.app WalkingCospan.left).hom).1 inferInstance).1
  have subsingleton : Subsingleton X := ⟨fun x y ↦
    injective (Subsingleton.elim (α := PUnit) _ _)⟩
  have surjective := ((isIso_iff_bijective (e.app WalkingCospan.one).hom).1 inferInstance).2
  obtain ⟨x, hx⟩ := surjective false
  obtain ⟨y, hy⟩ := surjective true
  exact Bool.false_ne_true (hx.symm.trans ((congrArg
    (fun z : X ↦ (e.app WalkingCospan.one).hom z) (subsingleton.elim x y)).trans hy))⟩

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod 7
private abbrev R : CommRingObjCat Type := .mk (A × A : Type)
private abbrev S : CommRingObjCat Type := .mk (A : Type)

private def projection (f : A × A →+* A) : R ⟶ S where
  hom := ↾f
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_zero f)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ map_one f)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ map_add f p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ map_mul f p.1 p.2) }

private noncomputable def supplied : F.mapCommRingObj.obj R ⟶ F.mapCommRingObj.obj S where
  hom :=
    { app := fun _ ↦ ↾Prod.fst
      naturality := by intros; simp }
  isRingHom := (F.mapCommRingObj.map (projection (RingHom.fst A A))).isRingHom

private abbrev recovered := carrierFF.mapCommRingObj.preimage supplied
private abbrev mapped := F.mapCommRingObj.map (projection (RingHom.snd A A))

example : recovered.hom (2, 5) = 2 ∧ recovered.hom (6, 3) = 6 := ⟨rfl, rfl⟩

example : mapped.hom.app WalkingCospan.left (2, 5) = (5 : A) ∧
    mapped.hom.app WalkingCospan.one (6, 3) = (3 : A) := ⟨rfl, rfl⟩

example : (F.mapCommRingObj.map recovered).hom.app WalkingCospan.right (4, 1) = (4 : A) := rfl

example : F.mapCommRingObj.map recovered = supplied := carrierFF.mapCommRingObj.map_preimage _

end CommRingFunctorFullyFaithfulTests
