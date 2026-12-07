/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberSlice
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberStage
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberStage
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
Over the Boolean parameter, swapping the two points moves the full target tuple. Two
choices in the omitted factor give distinct points of the same native pullback.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleFiberSliceTests

open HigherTupleFiberStageTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev comparison := map 3 2 carrierMap
private abbrev y := output false
private abbrev fibre := Types.PullbackObj comparison y
private abbrev fst : fibre ⟶ D P := ↾fun x ↦ x.val.1
private abbrev snd : fibre ⟶ Bool := ↾fun x ↦ x.val.2
private theorem comm : fst ≫ comparison = snd ≫ y :=
  ConcreteCategory.hom_ext _ _ fun x ↦ x.property
private theorem pb : IsPullback fst snd comparison y :=
  IsPullback.of_isLimit (c := PullbackCone.mk fst snd comm)
    (Types.pullbackLimitCone comparison y).isLimit

private abbrev home : Over Bool := Over.mk (𝟙 Bool)
private abbrev moved : Over Bool := Over.mk stageSwap
private def swap : moved ⟶ home := Over.homMk stageSwap (Category.comp_id _)

local notation "SR" => (fun _ : Bool ↦ CommRingObjCat.mk Z)
local notation "TR" => (fun j : J ↦ CommRingObjCat.mk (TargetRing j))

private abbrev choices := selectedCarrierJointChoices (R := SR) (S := TR)
  choose ringMap 3 2 q hq y

private def sliceRep : choices.RepresentableBy (Over.mk snd) :=
  selectedCarrierJointChoicesRepresentableBy (R := SR) (S := TR)
    choose ringMap 3 2 q hq y p hp pb

private def supplied (alt : Bool) : home ⟶ Over.mk snd :=
  Over.homMk (↾fun t ↦ ⟨(point false alt t, t),
    ConcreteCategory.congr_hom (sameOutput false alt) t⟩) rfl

private theorem suppliedCarrier (alt : Bool) : (swap ≫ supplied alt).left ≫ fst =
    stageSwap ≫ point false alt := rfl

private theorem forwardRead (alt i t : Bool) (c : Fin 2) :
    (((sliceRep.homEquiv (swap ≫ supplied alt) i).val ≫ coord Z 3 2 c) t) =
      values false alt i (!t) c := by
  change ((((swap ≫ supplied alt).left ≫ fst) ≫ sourceIso.hom) ≫
    Pi.π Sources i ≫ coord Z 3 2 c) t = _
  rw [suppliedCarrier, Category.assoc, Category.assoc, indexedProductRingIso_hom_π_assoc,
    map_coord 3 2 (p i) c, point, lift_coord_assoc]
  rfl

private def movedFamily (alt i : Bool) :
    selectedFactorJointFiber (R := SR) (S := TR) choose ringMap 3 2
      ((stageSwap ≫ y) ≫ targetIso.hom) i :=
  ⟨factorPoint true alt i, by
    rw [move_target]
    exact (family true alt i).property⟩

private def reconstruct (alt : Bool) : moved ⟶ Over.mk snd :=
  (sliceRep.homEquiv (X := moved)).symm (movedFamily alt)

private theorem nativeAssembled (alt : Bool) :
    ((reconstruct alt).left ≫ fst) =
      ((selectedCarrierTupleFiberEquiv choose ringMap 3 2 p q hp hq (stageSwap ≫ y)).symm
        (movedFamily alt)).val := by
  change pb.lift _ _ _ ≫ fst = _
  exact pb.lift_fst _ _ _

private theorem nativeStage (alt : Bool) : (reconstruct alt).left ≫ snd =
    stageSwap := by
  change pb.lift _ _ _ ≫ snd = _
  exact pb.lift_snd _ _ _

-- Both omitted choices are read through genuinely different points of the native pullback.
example : ((sliceRep.homEquiv (swap ≫ supplied false) true).val ≫ coord Z 3 2 0) false = 88 ∧
    ((sliceRep.homEquiv (swap ≫ supplied true) true).val ≫ coord Z 3 2 0) false = 120 :=
  ⟨(forwardRead false true false 0).trans (by decide),
   (forwardRead true true false 0).trans (by decide)⟩

private theorem movedFamily_val (alt i : Bool) : (movedFamily alt i).val =
    factorPoint true alt i := rfl

private theorem inverseRead (alt : Bool) :
    (((reconstruct alt).left ≫ fst ≫ coord P 3 2 0) false) true =
      values true alt true false 0 := by
  rw [← Category.assoc, nativeAssembled, selectedCarrierTupleFiberEquiv_symm_apply]
  change ((Pi.lift (fun i ↦ (movedFamily alt i).val) ≫ sourceIso.inv) ≫
    coord P 3 2 0 ≫ (p true).hom) false = _
  rw [Category.assoc, indexedProductRingIso_inv_coord_proj, Pi.lift_comp_π_assoc,
    movedFamily_val, factorPoint, lift_coord]
  rfl

example : (((reconstruct false).left ≫ fst ≫ coord P 3 2 0) false) true = 88 ∧
    (((reconstruct true).left ≫ fst ≫ coord P 3 2 0) false) true = 120 :=
  ⟨(inverseRead false).trans (by decide), (inverseRead true).trans (by decide)⟩

-- Read the entire moved target at both input stages and every factor and coordinate.
private theorem movedTargetRead (alt t : Bool) (j : J) (c : Fin 2) :
    ((reconstruct alt).left ≫ snd ≫ y ≫
      coord Q 3 2 c ≫ (q j).hom) t = reduction j (values false false false (!t) c) := by
  rw [← Category.assoc _ snd, nativeStage]
  change (output false ≫ coord Q 3 2 c ≫ (q j).hom) (!t) = _
  exact carrierRead false false (!t) j c

example (alt : Bool) :
    ((reconstruct alt).left ≫ snd ≫ y ≫ coord Q 3 2 1 ≫ (q 0).hom) false = 504 ∧
    ((reconstruct alt).left ≫ snd ≫ y ≫ coord Q 3 2 1 ≫ (q 0).hom) true = 24 :=
  ⟨(movedTargetRead alt false 0 1).trans (by decide),
   (movedTargetRead alt true 0 1).trans (by decide)⟩

example (alt : Bool) : sliceRep.homEquiv (swap ≫ supplied alt) =
    choices.map swap.op (sliceRep.homEquiv (supplied alt)) :=
  sliceRep.homEquiv_comp swap (supplied alt)

end HigherTupleFiberSliceTests
