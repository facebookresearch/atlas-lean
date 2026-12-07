/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Three factors over `ZMod 8` carry two coordinates of infinitesimal order two. In the
first factor the mixed product is nonzero. For the empty shape only the base
remains, and its nonzero tuple is retained by both comparison maps.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackRingTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 8
private abbrev Factor := ZMod 32
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev quotient : Factor →+* Base := ZMod.castHom (by decide : 8 ∣ 32) Base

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

variable (baseValue : Fin 2 → Base) (factorValue : I → Fin 2 → Factor)
  (baseCubic : ∀ j k l, baseValue j * baseValue k * baseValue l = 0)
  (factorCubic : ∀ i j k l, factorValue i j * factorValue i k * factorValue i l = 0)
  (compat : ∀ i j, quotient (factorValue i j) = baseValue j)

include compat in
private theorem tupleLegCondition (i : I) :
    point (factorValue i) (factorCubic i) ≫ tupleArrows I i = point baseValue baseCubic := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((point (factorValue i) (factorCubic i) ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_read, point_read]
  exact compat i j

private def pairPoint := WidePullback.lift (point baseValue baseCubic)
  (fun i ↦ point (factorValue i) (factorCubic i))
  (tupleLegCondition I baseValue factorValue baseCubic factorCubic compat)

private def rawCoord (j : Fin 2) : T ⟶ (carrier I : Type) :=
  WidePullbackCone.IsLimit.lift (carrierLimit I) (↾fun _ ↦ baseValue j)
    (fun i ↦ ↾fun _ ↦ factorValue i j)
    (fun i ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ compat i j))

private theorem rawCoord_base (j : Fin 2) : rawCoord I baseValue factorValue compat j ≫ (b I).hom =
    (↾fun _ ↦ baseValue j) := WidePullbackCone.IsLimit.lift_base (carrierLimit I) _ _ _
private theorem rawCoord_π (j : Fin 2) (i : I) :
    rawCoord I baseValue factorValue compat j ≫ (p I i).hom = (↾fun _ ↦ factorValue i j) :=
  WidePullbackCone.IsLimit.lift_π (carrierLimit I) _ _ _ i

private def carrierPoint : T ⟶ D (carrier I : Type) :=
  lift (carrier I : Type) 2 2 (rawCoord I baseValue factorValue compat) (by
    intro word
    rw [Fin.prod_univ_three]
    apply WidePullbackCone.IsLimit.hom_ext (carrierLimit I)
    · let x := rawCoord I baseValue factorValue compat
      let proj : (T ⟶ (carrier I : Type)) →+* (T ⟶ Base) :=
        ((yonedaCommRing.map (b I)).app (op T)).hom
      have h (j : Fin 2) : proj (x j) = (↾fun _ ↦ baseValue j) :=
        rawCoord_base I baseValue factorValue compat j
      change proj (x (word 0) * x (word 1) * x (word 2)) = proj 0
      rw [map_mul, map_mul, map_zero, h, h, h]
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ baseCubic (word 0) (word 1) (word 2))
    · intro i
      let x := rawCoord I baseValue factorValue compat
      let proj : (T ⟶ (carrier I : Type)) →+* (T ⟶ Factor) :=
        ((yonedaCommRing.map (p I i)).app (op T)).hom
      have h (j : Fin 2) : proj (x j) = (↾fun _ ↦ factorValue i j) :=
        rawCoord_π I baseValue factorValue compat j i
      change proj (x (word 0) * x (word 1) * x (word 2)) = proj 0
      rw [map_mul, map_mul, map_zero, h, h, h]
      exact ConcreteCategory.hom_ext _ _ (fun _ ↦ factorCubic i (word 0) (word 1) (word 2)))

private theorem forwardBase (j : Fin 2) :
    (carrierPoint I baseValue factorValue baseCubic factorCubic compat ≫
      (comparison I).hom ≫ WidePullback.base (tupleArrows I) ≫ coord Base 2 2 j) PUnit.unit =
      baseValue j := by
  have hb : (comparison I).hom ≫ WidePullback.base (tupleArrows I) = map 2 2 (b I) := by
    let c := widePullbackRingCone 2 2 (f I) (b I) (p I) (condition I)
    change (limit.isLimit (tupleDiagram I)).lift c ≫ WidePullback.base (tupleArrows I) = _
    exact (limit.isLimit (tupleDiagram I)).fac c none
  rw [← Category.assoc (comparison I).hom, hb, map_coord, ← Category.assoc, carrierPoint,
    lift_coord, rawCoord_base]
  rfl

private theorem forwardFactor (i : I) (j : Fin 2) :
    (carrierPoint I baseValue factorValue baseCubic factorCubic compat ≫
      (comparison I).hom ≫ WidePullback.π (tupleArrows I) i ≫ coord Factor 2 2 j) PUnit.unit =
      factorValue i j := by
  have hp : (comparison I).hom ≫ WidePullback.π (tupleArrows I) i = map 2 2 (p I i) := by
    let c := widePullbackRingCone 2 2 (f I) (b I) (p I) (condition I)
    change (limit.isLimit (tupleDiagram I)).lift c ≫ WidePullback.π (tupleArrows I) i = _
    exact (limit.isLimit (tupleDiagram I)).fac c (some i)
  rw [← Category.assoc (comparison I).hom, hp, map_coord, ← Category.assoc, carrierPoint,
    lift_coord, rawCoord_π]
  rfl

private theorem inverseBase (j : Fin 2) :
    (pairPoint I baseValue factorValue baseCubic factorCubic compat ≫ (comparison I).inv ≫
      coord (carrier I : Type) 2 2 j ≫ (b I).hom) PUnit.unit = baseValue j := by
  have h : (comparison I).inv ≫ coord (carrier I : Type) 2 2 j ≫ (b I).hom =
      WidePullback.base (tupleArrows I) ≫ coord Base 2 2 j := by
    rw [← Category.assoc]
    change (liftTuple 2 2 (f I) (b I) (p I) (condition I) (carrierLimit I) _ ≫ _) ≫ _ = _
    rw [liftTuple, lift_coord]
    exact WidePullbackCone.IsLimit.lift_base (carrierLimit I) _ _ _
  rw [h, pairPoint, WidePullback.lift_base_assoc, point_read]

private theorem inverseFactor (i : I) (j : Fin 2) :
    (pairPoint I baseValue factorValue baseCubic factorCubic compat ≫ (comparison I).inv ≫
      coord (carrier I : Type) 2 2 j ≫ (p I i).hom) PUnit.unit = factorValue i j := by
  have h : (comparison I).inv ≫ coord (carrier I : Type) 2 2 j ≫ (p I i).hom =
      WidePullback.π (tupleArrows I) i ≫ coord Factor 2 2 j := by
    rw [← Category.assoc]
    change (liftTuple 2 2 (f I) (b I) (p I) (condition I) (carrierLimit I) _ ≫ _) ≫ _ = _
    rw [liftTuple, lift_coord]
    exact WidePullbackCone.IsLimit.lift_π (carrierLimit I) _ _ _ i
  rw [h, pairPoint, WidePullback.lift_π_assoc, point_read]

private def threeValue (i : Fin 3) (j : Fin 2) : Factor := ![![4, 12], ![12, 20], ![20, 28]] i j
private def baseFour (_ : Fin 2) : Base := 4
private theorem threeCubic : ∀ i j k l, threeValue i j * threeValue i k * threeValue i l = 0 :=
  by decide
private theorem fourCubic : ∀ j k l, baseFour j * baseFour k * baseFour l = 0 := by decide
private theorem threeCompat : ∀ i j, quotient (threeValue i j) = baseFour j := by decide

private abbrev forwardThree := carrierPoint (Fin 3) baseFour threeValue fourCubic threeCubic
  threeCompat ≫ (comparison (Fin 3)).hom
private abbrev inverseThree := pairPoint (Fin 3) baseFour threeValue fourCubic threeCubic
  threeCompat ≫ (comparison (Fin 3)).inv

example (i : Fin 3) (j : Fin 2) :
    (forwardThree ≫ WidePullback.π (tupleArrows (Fin 3)) i ≫ coord Factor 2 2 j) PUnit.unit =
      threeValue i j := by
  simpa only [Category.assoc] using
    forwardFactor (Fin 3) baseFour threeValue fourCubic threeCubic threeCompat i j

example (i : Fin 3) (j : Fin 2) :
    (inverseThree ≫ coord (carrier (Fin 3) : Type) 2 2 j ≫ (p (Fin 3) i).hom) PUnit.unit =
      threeValue i j := by
  simpa only [Category.assoc] using
    inverseFactor (Fin 3) baseFour threeValue fourCubic threeCubic threeCompat i j

example (j : Fin 2) :
    (forwardThree ≫ WidePullback.base (tupleArrows (Fin 3)) ≫ coord Base 2 2 j) PUnit.unit = 4 ∧
    (inverseThree ≫ coord (carrier (Fin 3) : Type) 2 2 j ≫ (b (Fin 3)).hom) PUnit.unit = 4 := by
  simpa only [Category.assoc, baseFour] using
    And.intro (forwardBase (Fin 3) baseFour threeValue fourCubic threeCubic threeCompat j)
      (inverseBase (Fin 3) baseFour threeValue fourCubic threeCubic threeCompat j)

/-- The mixed quadratic on the first factor of the actual inverse tuple survives. -/
example :
    (inverseThree ≫ coord (carrier (Fin 3) : Type) 2 2 0 ≫ (p (Fin 3) 0).hom) PUnit.unit *
      (inverseThree ≫ coord (carrier (Fin 3) : Type) 2 2 1 ≫ (p (Fin 3) 0).hom) PUnit.unit ≠ 0 := by
  simp only [inverseThree, Category.assoc,
    inverseFactor (Fin 3) baseFour threeValue fourCubic threeCubic threeCompat]
  decide

private def emptyValue (j : Fin 2) : Base := ![2, 6] j
private def emptyFactor (i : Fin 0) : Fin 2 → Factor := i.elim0
private theorem emptyCubic : ∀ j k l, emptyValue j * emptyValue k * emptyValue l = 0 := by decide

/-- The base leg, not vacuity of the family of factors, determines the empty pullback. -/
example (j : Fin 2) :
    (carrierPoint (Fin 0) emptyValue emptyFactor emptyCubic (fun i ↦ i.elim0) (fun i ↦ i.elim0) ≫
      (comparison (Fin 0)).hom ≫ WidePullback.base (tupleArrows (Fin 0)) ≫
        coord Base 2 2 j) PUnit.unit = emptyValue j ∧
    (pairPoint (Fin 0) emptyValue emptyFactor emptyCubic (fun i ↦ i.elim0) (fun i ↦ i.elim0) ≫
      (comparison (Fin 0)).inv ≫ coord (carrier (Fin 0) : Type) 2 2 j ≫ (b (Fin 0)).hom)
        PUnit.unit = emptyValue j :=
  ⟨forwardBase (Fin 0) emptyValue emptyFactor emptyCubic _ _ j,
    inverseBase (Fin 0) emptyValue emptyFactor emptyCubic _ _ j⟩

end HigherTupleWidePullbackRingTests
