/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorSelection
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackFactorSelectionTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 16
private abbrev Factor := ZMod 512
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev quotient : Factor →+* Base := ZMod.castHom (by decide : 16 ∣ 512) Base

private def internalMap {A B : Type} [CommRing A] [CommRing B] (r : A →+* B) :
    CommRingObjCat.mk A ⟶ CommRingObjCat.mk B where
  hom := ↾fun x ↦ r x
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_zero)
      add_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_add ab.1 ab.2)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ r.map_one)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun ab ↦ r.map_mul ab.1 ab.2) }

variable (I : Type)

private abbrev ringArrow (_ : I) := CommRingCat.ofHom quotient
private abbrev carrier := widePullback (CommRingCat.of Base) (fun _ : I ↦ CommRingCat.of Factor)
  (ringArrow I)
private abbrev f (_ : I) : CommRingObjCat.mk Factor ⟶ CommRingObjCat.mk Base := internalMap quotient
private abbrev b := internalMap (WidePullback.base (ringArrow I)).hom
private abbrev p (i : I) := internalMap (WidePullback.π (ringArrow I) i).hom

private theorem condition (i : I) : (p I i).hom ≫ (f I i).hom = (b I).hom :=
  congrArg ((forget CommRingCat).map) (WidePullback.π_arrow (ringArrow I) i)

private def diagramIso :
    WidePullbackShape.wideCospan (CommRingCat.of Base) (fun _ : I ↦ CommRingCat.of Factor)
        (ringArrow I) ⋙ forget CommRingCat ≅
      WidePullbackShape.wideCospan Base (fun _ : I ↦ Factor) (fun i ↦ (f I i).hom) :=
  NatIso.ofComponents (fun i ↦ by cases i <;> exact Iso.refl _) (by
    intro a b g
    cases g with
    | id a => cases a <;> rfl
    | term i => rfl)

private def carrierLimit : IsLimit
    (WidePullbackCone.mk (b I).hom (fun i ↦ (p I i).hom) (condition I)) := by
  let source := (forget CommRingCat).mapCone
    (limit.cone (WidePullbackShape.wideCospan _ _ (ringArrow I)))
  let target := (Cone.postcompose (diagramIso I).hom).obj source
  have lim : IsLimit target := (IsLimit.postcomposeHomEquiv (diagramIso I) source).symm
    (isLimitOfPreserves (forget CommRingCat) (limit.isLimit _))
  exact IsLimit.ofIsoLimit lim (WidePullbackCone.ext (Iso.refl _)
    (by
      change (𝟙 (carrier I : Type)) ≫ (b I).hom = (b I).hom ≫ 𝟙 Base
      rw [Category.id_comp, Category.comp_id])
    (fun i ↦ by
      change (𝟙 (carrier I : Type)) ≫ (p I i).hom = (p I i).hom ≫ 𝟙 Factor
      rw [Category.id_comp, Category.comp_id]))

private abbrev tupleArrows := fun i ↦ map 2 2 (f I i)
private abbrev tupleDiagram := WidePullbackShape.wideCospan (D Base)
  (fun _ : I ↦ D Factor) (tupleArrows I)
private abbrev comparison := widePullbackRingIso 2 2 (f I) (b I) (p I) (condition I)
  (carrierLimit I) (limit.cone (tupleDiagram I)) (limit.isLimit _)

private def point {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) : T ⟶ D S :=
  lift S 2 2 (fun i ↦ ↾fun _ ↦ a i) (by
    intro word
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.hom_ext _ _ (fun _ ↦ ha (word 0) (word 1) (word 2)))

private theorem point_read {S : Type} [CommRing S] (a : Fin 2 → S)
    (ha : ∀ i j k, a i * a j * a k = 0) (j : Fin 2) :
    (point a ha ≫ coord S 2 2 j) PUnit.unit = a j :=
  ConcreteCategory.congr_hom (lift_coord S 2 2 _ _ j) PUnit.unit

private def baseValues : Fin 2 → Base := ![8, 0]
private def values : Fin 3 → Fin 2 → Factor := ![![8, 16], ![24, 16], ![8, 32]]
private theorem baseCubic : ∀ i j k, baseValues i * baseValues j * baseValues k = 0 := by decide
private theorem factorCubic : ∀ i j k l, values i j * values i k * values i l = 0 := by decide
private theorem compatible : ∀ i j, quotient (values i j) = baseValues j := by decide

private theorem pointCondition (i : Fin 3) :
    point (values i) (factorCubic i) ≫ tupleArrows (Fin 3) i = point baseValues baseCubic := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((point (values i) (factorCubic i) ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_read, point_read]
  exact compatible i j

private def input : T ⟶ widePullback (D Base) (fun _ : Fin 3 ↦ D Factor) (tupleArrows (Fin 3)) :=
  WidePullback.lift (point baseValues baseCubic) (fun i ↦ point (values i) (factorCubic i))
    pointCondition

private def selector : Fin 3 → Fin 3 := ![1, 0, 1]

section Readback

variable {J : Type} (select : J → Fin 3)

private abbrev selectedRingMap :=
  widePullbackFactorRingMap (f (Fin 3)) select (b (Fin 3)) (p (Fin 3)) (condition (Fin 3))
    (b J) (p J) (condition J) (carrierLimit J)

private abbrev ringPath : T ⟶ widePullback (D Base) (fun _ : J ↦ D Factor) (tupleArrows J) :=
  input ≫ (comparison (Fin 3)).inv ≫ map 2 2 (selectedRingMap select) ≫ (comparison J).hom

private abbrev selectedTupleMap :=
  widePullbackTupleFactorMap (f (Fin 3)) select 2 2
    (limit.cone (tupleDiagram (Fin 3))) (limit.cone (tupleDiagram J)) (limit.isLimit _)

private abbrev tuplePath : T ⟶ widePullback (D Base) (fun _ : J ↦ D Factor) (tupleArrows J) :=
  input ≫ selectedTupleMap select

-- The ring path is computed by the carrier lift and the two original comparisons.
private theorem ring_path_factor (j : J) :
    ringPath select ≫ WidePullback.π (tupleArrows J) j = point (values (select j))
      (factorCubic (select j)) := by
  have hr : selectedRingMap select ≫ p J j = p (Fin 3) (select j) :=
    CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_π (carrierLimit J) _ _ _ j)
  have ht : (comparison J).hom ≫ WidePullback.π (tupleArrows J) j = map 2 2 (p J j) :=
    widePullbackRingIso_hom_π 2 2 (f J) (b J) (p J) (condition J) (carrierLimit J)
      (limit.cone (tupleDiagram J)) (limit.isLimit _) j
  have hs : (comparison (Fin 3)).inv ≫ map 2 2 (p (Fin 3) (select j)) =
      WidePullback.π (tupleArrows (Fin 3)) (select j) :=
    widePullbackRingIso_inv_π 2 2 (f (Fin 3)) (b (Fin 3)) (p (Fin 3)) (condition (Fin 3))
      (carrierLimit (Fin 3)) (limit.cone (tupleDiagram (Fin 3))) (limit.isLimit _) (select j)
  simp only [ringPath, Category.assoc]
  rw [ht, ← map_comp, hr, hs, input, WidePullback.lift_π]

private theorem ring_path_base :
    ringPath select ≫ WidePullback.base (tupleArrows J) = point baseValues baseCubic := by
  have hr : selectedRingMap select ≫ b J = b (Fin 3) :=
    CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_base (carrierLimit J) _ _ _)
  have ht : (comparison J).hom ≫ WidePullback.base (tupleArrows J) = map 2 2 (b J) :=
    widePullbackRingIso_hom_base 2 2 (f J) (b J) (p J) (condition J) (carrierLimit J)
      (limit.cone (tupleDiagram J)) (limit.isLimit _)
  have hs : (comparison (Fin 3)).inv ≫ map 2 2 (b (Fin 3)) =
      WidePullback.base (tupleArrows (Fin 3)) :=
    widePullbackRingIso_inv_base 2 2 (f (Fin 3)) (b (Fin 3)) (p (Fin 3)) (condition (Fin 3))
      (carrierLimit (Fin 3)) (limit.cone (tupleDiagram (Fin 3))) (limit.isLimit _)
  simp only [ringPath, Category.assoc]
  rw [ht, ← map_comp, hr, hs, input, WidePullback.lift_base]

-- The tuple path is computed by the native wide-cone lift without the comparison law.
private theorem tuple_path_factor (j : J) :
    tuplePath select ≫ WidePullback.π (tupleArrows J) j = point (values (select j))
      (factorCubic (select j)) := by
  have h : selectedTupleMap select ≫ WidePullback.π (tupleArrows J) j =
      WidePullback.π (tupleArrows (Fin 3)) (select j) :=
    WidePullbackCone.IsLimit.lift_π (limit.isLimit (tupleDiagram J)) _ _ _ j
  simp only [tuplePath, Category.assoc]
  rw [h, input, WidePullback.lift_π]

private theorem tuple_path_base :
    tuplePath select ≫ WidePullback.base (tupleArrows J) = point baseValues baseCubic := by
  have h : selectedTupleMap select ≫ WidePullback.base (tupleArrows J) =
      WidePullback.base (tupleArrows (Fin 3)) :=
    WidePullbackCone.IsLimit.lift_base (limit.isLimit (tupleDiagram J)) _ _ _
  simp only [tuplePath, Category.assoc]
  rw [h, input, WidePullback.lift_base]

private def mixedWord (z : T ⟶ D Factor) : Factor :=
  (z ≫ coord Factor 2 2 0) PUnit.unit * (z ≫ coord Factor 2 2 1) PUnit.unit

private theorem mixedWord_point (i : Fin 3) :
    mixedWord (point (values i) (factorCubic i)) = values i 0 * values i 1 := by
  simp only [mixedWord, point_read]

end Readback

example : mixedWord (ringPath selector ≫ WidePullback.π (tupleArrows (Fin 3)) 0) = 384 ∧
    mixedWord (ringPath selector ≫ WidePullback.π (tupleArrows (Fin 3)) 1) = 128 ∧
    mixedWord (ringPath selector ≫ WidePullback.π (tupleArrows (Fin 3)) 2) = 384 := by
  rw [ring_path_factor selector 0, ring_path_factor selector 1, ring_path_factor selector 2]
  rw [mixedWord_point, mixedWord_point, mixedWord_point]
  decide

example : mixedWord (tuplePath selector ≫ WidePullback.π (tupleArrows (Fin 3)) 0) = 384 ∧
    mixedWord (tuplePath selector ≫ WidePullback.π (tupleArrows (Fin 3)) 1) = 128 ∧
    mixedWord (tuplePath selector ≫ WidePullback.π (tupleArrows (Fin 3)) 2) = 384 := by
  rw [tuple_path_factor selector 0, tuple_path_factor selector 1, tuple_path_factor selector 2]
  rw [mixedWord_point, mixedWord_point, mixedWord_point]
  decide

private abbrev emptySelector : Fin 0 → Fin 3 := Fin.elim0

example : ((ringPath emptySelector ≫ WidePullback.base (tupleArrows (Fin 0))) ≫
    coord Base 2 2 0) PUnit.unit = 8 ∧
    ((ringPath emptySelector ≫ WidePullback.base (tupleArrows (Fin 0))) ≫
      coord Base 2 2 1) PUnit.unit = 0 := by
  rw [ring_path_base emptySelector, point_read, point_read]
  decide

example : ((tuplePath emptySelector ≫ WidePullback.base (tupleArrows (Fin 0))) ≫
    coord Base 2 2 0) PUnit.unit = 8 ∧
    ((tuplePath emptySelector ≫ WidePullback.base (tupleArrows (Fin 0))) ≫
      coord Base 2 2 1) PUnit.unit = 0 := by
  rw [tuple_path_base emptySelector, point_read, point_read]
  decide

end HigherTupleWidePullbackFactorSelectionTest
