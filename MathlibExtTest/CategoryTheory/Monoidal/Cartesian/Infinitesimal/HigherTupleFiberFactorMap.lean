/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiberFactorMap
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductFiber

/-!
Both observations select the same source label, but they reduce into different rings.
Reduction of the source ring retains two distinct choices at the omitted label.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleFiberFactorMapTests

open HigherTupleIndexedProductFiberTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev NewSource := ZMod 64
private def newModulus : J → ℕ := ![64, 32]
private abbrev NewTarget (j : J) := ZMod (newModulus j)
private abbrev P' := Bool → NewSource
private abbrev Q' := ∀ j, NewTarget j

private def internal {X Y : Type} [CommRing X] [CommRing Y] (f : X →+* Y) :
    CommRingObjCat.mk X ⟶ CommRingObjCat.mk Y where
  hom := ↾fun x ↦ f x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ f.map_zero
      one_hom := ConcreteCategory.hom_ext _ _ fun _ ↦ f.map_one
      add_hom := ConcreteCategory.hom_ext _ _ fun x ↦ f.map_add x.1 x.2
      mul_hom := ConcreteCategory.hom_ext _ _ fun x ↦ f.map_mul x.1 x.2 }

private abbrev aRing : Z →+* NewSource := ZMod.castHom (by decide : 64 ∣ 1024) NewSource
private theorem bDvd : ∀ j, newModulus j ∣ modulus j := by decide
private theorem rDvd : ∀ j, newModulus j ∣ 64 := by decide
private abbrev bRing (j : J) : TargetRing j →+* NewTarget j := ZMod.castHom (bDvd j) (NewTarget j)
private abbrev rRing (j : J) : NewSource →+* NewTarget j := ZMod.castHom (rDvd j) (NewTarget j)
private abbrev a (_ : Bool) := internal aRing
private abbrev b (j : J) := internal (bRing j)
private abbrev r' (j : J) := internal (rRing j)
private theorem sq (j : J) : ringMap j ≫ b j = a (choose j) ≫ r' j := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  exact DFunLike.congr_fun (RingHom.ext_zmod ((bRing j).comp (reduction j))
    ((rRing j).comp aRing)) x

private abbrev p' (i : Bool) := project (fun _ : Bool ↦ NewSource) i
private abbrev q' (j : J) := project NewTarget j
private abbrev hp' : IsLimit (Fan.mk (P' : Type) (fun i ↦ (p' i).hom)) :=
  (Types.productLimitCone (fun _ : Bool ↦ NewSource)).isLimit
private abbrev hq' : IsLimit (Fan.mk (Q' : Type) (fun j ↦ (q' j).hom)) :=
  (Types.productLimitCone NewTarget).isLimit

private abbrev A := indexedRingFactorMap id (fun i ↦ p i ≫ a i) p' hp'
private abbrev B := indexedRingFactorMap id (fun j ↦ q j ≫ b j) q' hq'
private abbrev movedTarget := output ≫ map 3 2 B
private abbrev movedComparison := selectedCarrierTupleFiberEquiv
  choose r' 3 2 p' q' hp' hq' movedTarget

private abbrev F' := indexedRingFactorMap id (fun j ↦ p' (choose j) ≫ r' j) q' hq'

local notation "OldSources" => (fun _ : Bool ↦ CommRingObjCat.mk Z)
local notation "NewSources" => (fun _ : Bool ↦ CommRingObjCat.mk NewSource)
local notation "OldTargets" => (fun j : J ↦ CommRingObjCat.mk (TargetRing j))
local notation "NewTargets" => (fun j : J ↦ CommRingObjCat.mk (NewTarget j))

private def movedPoint (alt : Bool) : {x : T ⟶ D P' // x ≫ map 3 2 F' = movedTarget} :=
  selectedCarrierTupleFiberMap (R := OldSources) (R' := NewSources)
    (S := OldTargets) (S' := NewTargets) choose ringMap r' a b sq 3 2 q q' hq hq' p p' hp'
    output (fiberPoint alt)

private abbrev movedChoice (alt i : Bool) :=
  selectedCarrierJointChoiceMap choose ringMap r' a b sq 3 2 q q' hq hq' output i
    (comparison (fiberPoint alt) i)

-- Follow the actual carrier lift to a source projection of the new comparison.
private theorem readCarrier (alt i : Bool) (c : Fin 2) :
    ((movedComparison (movedPoint alt) i).val ≫ coord NewSource 3 2 c) PUnit.unit =
      aRing (values alt i c) := by
  rw [selectedCarrierTupleFiberEquiv_apply]
  change (((point alt ≫ map 3 2 A) ≫ map 3 2 (p' i)) ≫ coord NewSource 3 2 c) PUnit.unit = _
  simp only [Category.assoc, ← map_comp, indexedRingFactorMap_comp, id_eq]
  rw [map_coord 3 2 (p i ≫ a i) c, point, lift_coord_assoc]
  rfl

-- On the factor route the new choice has the old factor point followed by its ring map.
private theorem readChoice (alt i : Bool) (c : Fin 2) :
    ((movedChoice alt i).val ≫ coord NewSource 3 2 c) PUnit.unit = aRing (values alt i c) := by
  change (((comparison (fiberPoint alt) i).val ≫ map 3 2 (a i)) ≫
    coord NewSource 3 2 c) PUnit.unit = _
  rw [Category.assoc, map_coord]
  change aRing (((comparison (fiberPoint alt) i).val ≫ coord Z 3 2 c) PUnit.unit) = _
  rw [forwardRead]

example : ((movedComparison (movedPoint false) true).val ≫ coord NewSource 3 2 0) PUnit.unit = 8 ∧
    ((movedComparison (movedPoint true) true).val ≫ coord NewSource 3 2 0) PUnit.unit = 40 :=
  ⟨(readCarrier false true 0).trans (by decide), (readCarrier true true 0).trans (by decide)⟩

example : ((movedChoice false true).val ≫ coord NewSource 3 2 0) PUnit.unit = 8 ∧
    ((movedChoice true true).val ≫ coord NewSource 3 2 0) PUnit.unit = 40 :=
  ⟨(readChoice false true 0).trans (by decide), (readChoice true true 0).trans (by decide)⟩

private def readTarget (j : J) (c : Fin 2) : NewTarget j :=
  (movedTarget ≫ coord Q' 3 2 c ≫ (q' j).hom) PUnit.unit

private theorem readTarget_eq (j : J) (c : Fin 2) :
    readTarget j c = bRing j (reduction j (values false false c)) := by
  unfold readTarget
  rw [Category.assoc output, map_coord_assoc]
  have h : B.hom ≫ (q' j).hom = (q j).hom ≫ (b j).hom :=
    congrArg (fun f ↦ f.hom) (indexedRingFactorMap_comp id (fun j ↦ q j ≫ b j) q' hq' j)
  rw [h, output]
  simp only [Category.assoc]
  change bRing j ((point false ≫ map 3 2 carrierMap ≫ coord Q 3 2 c ≫ (q j).hom)
    PUnit.unit) = _
  rw [carrierRead]

example : (readTarget 0 0, readTarget 0 1) = (40, 24) ∧
    (readTarget 1 0, readTarget 1 1) = (8, 24) := by
  rw [readTarget_eq, readTarget_eq, readTarget_eq, readTarget_eq]
  decide

-- The two observations of the selected factor give the two distinct reduced tuples.
example (j : J) (c : Fin 2) :
    ((movedComparison (movedPoint false) false).val ≫ map 3 2 (r' j) ≫
      coord (NewTarget j) 3 2 c) PUnit.unit = readTarget j c ∧
    ((movedChoice false false).val ≫ map 3 2 (r' j) ≫
      coord (NewTarget j) 3 2 c) PUnit.unit = readTarget j c := by
  rw [map_coord, readTarget_eq]
  change rRing j (((movedComparison (movedPoint false) false).val ≫ coord NewSource 3 2 c)
    PUnit.unit) = _ ∧ rRing j (((movedChoice false false).val ≫ coord NewSource 3 2 c)
      PUnit.unit) = _
  rw [readCarrier, readChoice]
  fin_cases j <;> fin_cases c <;> decide

example (alt : Bool) : movedComparison (movedPoint alt) = movedChoice alt :=
  selectedCarrierTupleFiberEquiv_factorMap (R := OldSources) (R' := NewSources)
    (S := OldTargets) (S' := NewTargets) choose ringMap r' a b sq 3 2 q q' hq hq'
    p p' hp' hp output (fiberPoint alt)

end HigherTupleFiberFactorMapTests
