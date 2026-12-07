/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectedCospan
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackSelectedCospanTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 3 2

private def internalMap {A B : Type} [CommRing A] [CommRing B] (r : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ r x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_mul ab.1 ab.2) }

section Cones

variable {F B : Type} [CommRing F] [CommRing B] (cut : F →+* B) (I : Type)

private abbrev ringArrow (_ : I) := CommRingCat.ofHom cut
private abbrev carrier := widePullback (CommRingCat.of B) (fun _ : I ↦ CommRingCat.of F)
  (ringArrow cut I)
private abbrev f (_ : I) : CommRingObjCat.mk F ⟶ CommRingObjCat.mk B := internalMap cut
private abbrev b := internalMap (WidePullback.base (ringArrow cut I)).hom
private abbrev p (i : I) := internalMap (WidePullback.π (ringArrow cut I) i).hom

private theorem condition (i : I) : (p cut I i).hom ≫ (f cut I i).hom = (b cut I).hom :=
  congrArg ((forget CommRingCat).map) (WidePullback.π_arrow (ringArrow cut I) i)

private def diagramIso :
    WidePullbackShape.wideCospan (CommRingCat.of B) (fun _ : I ↦ CommRingCat.of F)
        (ringArrow cut I) ⋙ forget CommRingCat ≅
      WidePullbackShape.wideCospan B (fun _ : I ↦ F) (fun i ↦ (f cut I i).hom) :=
  NatIso.ofComponents (fun i ↦ by cases i <;> exact Iso.refl _) (by
    intro a b g
    cases g with
    | id a => cases a <;> rfl
    | term i => rfl)

private def carrierLimit : IsLimit
    (WidePullbackCone.mk (b cut I).hom (fun i ↦ (p cut I i).hom) (condition cut I)) := by
  let source := (forget CommRingCat).mapCone
    (limit.cone (WidePullbackShape.wideCospan _ _ (ringArrow cut I)))
  let target := (Cone.postcompose (diagramIso cut I).hom).obj source
  have lim : IsLimit target := (IsLimit.postcomposeHomEquiv (diagramIso cut I) source).symm
    (isLimitOfPreserves (forget CommRingCat) (limit.isLimit _))
  exact IsLimit.ofIsoLimit lim (WidePullbackCone.ext (Iso.refl _)
    (by
      change (𝟙 (carrier cut I : Type)) ≫ (b cut I).hom = (b cut I).hom ≫ 𝟙 B
      rw [Category.id_comp, Category.comp_id])
    (fun i ↦ by
      change (𝟙 (carrier cut I : Type)) ≫ (p cut I i).hom = (p cut I i).hom ≫ 𝟙 F
      rw [Category.id_comp, Category.comp_id]))

private abbrev tupleArrows := fun i ↦ map 3 2 (f cut I i)
private abbrev tupleDiagram := WidePullbackShape.wideCospan (D B)
  (fun _ : I ↦ D F) (tupleArrows cut I)
private abbrev comparison := widePullbackRingIso 3 2 (f cut I) (b cut I) (p cut I)
  (condition cut I) (carrierLimit cut I) (limit.cone (tupleDiagram cut I)) (limit.isLimit _)

end Cones

private def point {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k l, a i * a j * a k * a l = 0) : T ⟶ D S :=
  lift S 3 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_four]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2) (word 3)))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k l, a i * a j * a k * a l = 0) (j : Fin 2) :
    (point a ha ≫ coord S 3 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 3 2 _ _ j) PUnit.unit

private theorem point_map_read {S S' : Type} [CommRing S] [CommRing S']
    (a : Fin 2 → S) (ha : ∀ i j k l, a i * a j * a k * a l = 0) (r : S →+* S') (j : Fin 2) :
    (point a ha ≫ map 3 2 (internalMap r) ≫ coord S' 3 2 j) PUnit.unit = r (a j) := by
  rw [map_coord, ← Category.assoc]
  change r ((point a ha ≫ coord S 3 2 j) PUnit.unit) = _
  rw [point_read]

private abbrev SourceBase := ZMod 32
private abbrev SourceFactor := ZMod 1024
private abbrev TargetBase := ZMod 16
private abbrev TargetFactor := ZMod 512
private abbrev sourceCut : SourceFactor →+* SourceBase :=
  ZMod.castHom (by decide : 32 ∣ 1024) SourceBase
private abbrev targetCut : TargetFactor →+* TargetBase :=
  ZMod.castHom (by decide : 16 ∣ 512) TargetBase
private abbrev baseRed : SourceBase →+* TargetBase := ZMod.castHom (by decide : 16 ∣ 32) TargetBase
private abbrev factorRed : SourceFactor →+* TargetFactor :=
  ZMod.castHom (by decide : 512 ∣ 1024) TargetFactor
private abbrev I := Fin 3
private abbrev sourceArrows :=
  tupleArrows (F := SourceFactor) (B := SourceBase) sourceCut I

private def baseValues : Fin 2 → SourceBase := ![8, 24]
private def values : I → Fin 2 → SourceFactor := ![![520, 24], ![40, 536], ![72, 24]]
private theorem baseWords :
    ∀ i j k l, baseValues i * baseValues j * baseValues k * baseValues l = 0 := by decide
private theorem factorWords : ∀ i j k l m, values i j * values i k * values i l * values i m = 0 :=
  by decide
private theorem compatible : ∀ i j, sourceCut (values i j) = baseValues j := by decide

private theorem pointCondition (i : I) :
    point (S := SourceFactor) (values i) (factorWords i) ≫ sourceArrows i =
      point (S := SourceBase) baseValues baseWords := by
  apply hom_ext SourceBase 3 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, point_map_read, point_read]
  exact compatible i j

private def input : T ⟶ widePullback (D SourceBase) (fun _ : I ↦ D SourceFactor)
    (sourceArrows) :=
  WidePullback.lift (point (S := SourceBase) baseValues baseWords)
    (fun i ↦ point (S := SourceFactor) (values i) (factorWords i)) pointCondition

private def selector : I → I := ![1, 0, 1]

section Selection

variable {J : Type} (select : J → I)

private theorem cospanSquare (j : J) :
    f sourceCut I (select j) ≫ internalMap baseRed = internalMap factorRed ≫ f targetCut J j := by
  apply CommRingObjCat.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  let z : SourceFactor := t
  change (baseRed.comp sourceCut) z = (targetCut.comp factorRed) z
  exact DFunLike.congr_fun (RingHom.ext_zmod (baseRed.comp sourceCut) (targetCut.comp factorRed)) z

private abbrev selectedRingMap :=
  widePullbackSelectedCospanRingMap (f sourceCut I) (f targetCut J) select
    (b sourceCut I) (p sourceCut I) (condition sourceCut I) (b targetCut J) (p targetCut J)
    (condition targetCut J) (carrierLimit targetCut J) (internalMap baseRed)
    (fun _ ↦ internalMap factorRed) (cospanSquare select)

private abbrev selectedTupleMap :=
  widePullbackSelectedCospanTupleMap (f sourceCut I) (f targetCut J) select
    (internalMap baseRed) (fun _ ↦ internalMap factorRed) (cospanSquare select) 3 2
    (limit.cone (tupleDiagram sourceCut I)) (limit.cone (tupleDiagram targetCut J))
    (limit.isLimit _)

private abbrev ringPath : T ⟶ widePullback (D TargetBase) (fun _ : J ↦ D TargetFactor)
    (tupleArrows targetCut J) :=
  input ≫ (comparison sourceCut I).inv ≫ map 3 2 (selectedRingMap select) ≫
    (comparison targetCut J).hom

private abbrev tuplePath : T ⟶ widePullback (D TargetBase) (fun _ : J ↦ D TargetFactor)
    (tupleArrows targetCut J) := input ≫ selectedTupleMap select

-- The ring path uses the carrier lift and the original comparisons separately.
private theorem ring_path_factor (j : J) :
    ringPath select ≫ WidePullback.π (tupleArrows targetCut J) j =
      point (S := SourceFactor) (values (select j)) (factorWords (select j)) ≫
        map 3 2 (internalMap factorRed) := by
  have hr : selectedRingMap select ≫ p targetCut J j = p sourceCut I (select j) ≫
      internalMap factorRed :=
    CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_π (carrierLimit targetCut J) _ _ _ j)
  have ht : (comparison targetCut J).hom ≫ WidePullback.π (tupleArrows targetCut J) j =
      map 3 2 (p targetCut J j) :=
    widePullbackRingIso_hom_π 3 2 (f targetCut J) (b targetCut J) (p targetCut J)
      (condition targetCut J) (carrierLimit targetCut J) (limit.cone (tupleDiagram targetCut J))
      (limit.isLimit _) j
  have hs : (comparison sourceCut I).inv ≫ map 3 2 (p sourceCut I (select j)) =
      WidePullback.π (sourceArrows) (select j) :=
    widePullbackRingIso_inv_π 3 2 (f sourceCut I) (b sourceCut I) (p sourceCut I)
      (condition sourceCut I) (carrierLimit sourceCut I) (limit.cone (tupleDiagram sourceCut I))
      (limit.isLimit _) (select j)
  simp only [ringPath, Category.assoc]
  rw [ht, ← map_comp, hr, map_comp, reassoc_of% hs, input, WidePullback.lift_π_assoc]

private theorem ring_path_base :
    ringPath select ≫ WidePullback.base (tupleArrows targetCut J) =
      point (S := SourceBase) baseValues baseWords ≫ map 3 2 (internalMap baseRed) := by
  have hr : selectedRingMap select ≫ b targetCut J = b sourceCut I ≫ internalMap baseRed :=
    CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_base (carrierLimit targetCut J) _ _ _)
  have ht : (comparison targetCut J).hom ≫ WidePullback.base (tupleArrows targetCut J) =
      map 3 2 (b targetCut J) :=
    widePullbackRingIso_hom_base 3 2 (f targetCut J) (b targetCut J) (p targetCut J)
      (condition targetCut J) (carrierLimit targetCut J) (limit.cone (tupleDiagram targetCut J))
      (limit.isLimit _)
  have hs : (comparison sourceCut I).inv ≫ map 3 2 (b sourceCut I) =
      WidePullback.base (sourceArrows) :=
    widePullbackRingIso_inv_base 3 2 (f sourceCut I) (b sourceCut I) (p sourceCut I)
      (condition sourceCut I) (carrierLimit sourceCut I) (limit.cone (tupleDiagram sourceCut I))
      (limit.isLimit _)
  simp only [ringPath, Category.assoc]
  rw [ht, ← map_comp, hr, map_comp, reassoc_of% hs, input, WidePullback.lift_base_assoc]

-- The tuple path uses the native target limit directly.
private theorem tuple_path_factor (j : J) :
    tuplePath select ≫ WidePullback.π (tupleArrows targetCut J) j =
      point (S := SourceFactor) (values (select j)) (factorWords (select j)) ≫
        map 3 2 (internalMap factorRed) := by
  have h : selectedTupleMap select ≫ WidePullback.π (tupleArrows targetCut J) j =
      WidePullback.π (sourceArrows) (select j) ≫ map 3 2 (internalMap factorRed) :=
    WidePullbackCone.IsLimit.lift_π (limit.isLimit (tupleDiagram targetCut J)) _ _ _ j
  simp only [tuplePath, Category.assoc]
  rw [h, input, WidePullback.lift_π_assoc]

private theorem tuple_path_base :
    tuplePath select ≫ WidePullback.base (tupleArrows targetCut J) =
      point (S := SourceBase) baseValues baseWords ≫ map 3 2 (internalMap baseRed) := by
  have h : selectedTupleMap select ≫ WidePullback.base (tupleArrows targetCut J) =
      WidePullback.base (sourceArrows) ≫ map 3 2 (internalMap baseRed) :=
    WidePullbackCone.IsLimit.lift_base (limit.isLimit (tupleDiagram targetCut J)) _ _ _
  simp only [tuplePath, Category.assoc]
  rw [h, input, WidePullback.lift_base_assoc]

end Selection

private def mixedWord (z : T ⟶ D TargetFactor) : TargetFactor :=
  (z ≫ coord TargetFactor 3 2 0) PUnit.unit * (z ≫ coord TargetFactor 3 2 1) PUnit.unit

private theorem mixedWord_point (i : I) :
    mixedWord (point (S := SourceFactor) (values i) (factorWords i) ≫
      map 3 2 (internalMap factorRed)) =
      factorRed (values i 0) * factorRed (values i 1) := by
  simp only [mixedWord, Category.assoc]
  rw [point_map_read (S := SourceFactor) (values i) (factorWords i) factorRed 0,
    point_map_read (S := SourceFactor) (values i) (factorWords i) factorRed 1]

example : mixedWord (ringPath selector ≫ WidePullback.π (tupleArrows targetCut I) 0) = 448 ∧
    mixedWord (ringPath selector ≫ WidePullback.π (tupleArrows targetCut I) 1) = 192 ∧
    mixedWord (ringPath selector ≫ WidePullback.π (tupleArrows targetCut I) 2) = 448 := by
  rw [ring_path_factor selector 0, ring_path_factor selector 1, ring_path_factor selector 2]
  rw [mixedWord_point, mixedWord_point, mixedWord_point]
  decide

example : mixedWord (tuplePath selector ≫ WidePullback.π (tupleArrows targetCut I) 0) = 448 ∧
    mixedWord (tuplePath selector ≫ WidePullback.π (tupleArrows targetCut I) 1) = 192 ∧
    mixedWord (tuplePath selector ≫ WidePullback.π (tupleArrows targetCut I) 2) = 448 := by
  rw [tuple_path_factor selector 0, tuple_path_factor selector 1, tuple_path_factor selector 2]
  rw [mixedWord_point, mixedWord_point, mixedWord_point]
  decide

private abbrev emptySelector : Fin 0 → I := Fin.elim0

-- No target factors remain, but both paths still reduce the original base coordinates.
example (j : Fin 2) :
    ((ringPath emptySelector ≫ WidePullback.base (tupleArrows targetCut (Fin 0))) ≫
      coord TargetBase 3 2 j) PUnit.unit = 8 := by
  rw [ring_path_base emptySelector, Category.assoc, point_map_read]
  fin_cases j <;> decide

example (j : Fin 2) :
    ((tuplePath emptySelector ≫ WidePullback.base (tupleArrows targetCut (Fin 0))) ≫
      coord TargetBase 3 2 j) PUnit.unit = 8 := by
  rw [tuple_path_base emptySelector, Category.assoc, point_map_read]
  fin_cases j <;> decide

end HigherTupleWidePullbackSelectedCospanTest
