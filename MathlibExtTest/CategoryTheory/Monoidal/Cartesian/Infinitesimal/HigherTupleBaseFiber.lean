/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
Two families of order-two tuples modulo 64 restrict to the same nonzero base
modulo 8 but have different mixed quadratic values. The empty diagram keeps
the fixed base tuple even though there are no factors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace HigherTupleBaseFiberTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 8
private abbrev Factor := ZMod 64
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev quotient : Factor →+* Base := ZMod.castHom (by decide : 8 ∣ 64) Base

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

private abbrev fiberEquiv (a : T ⟶ D Base) :
    {z : T ⟶ D (carrier I : Type) // z ≫ map 2 2 (b I) = a} ≃
      (∀ i : I, {x : T ⟶ D Factor // x ≫ tupleArrows I i = a}) :=
  widePullbackRingBaseFiberEquiv 2 2 (f I) (b I) (p I) (condition I) (carrierLimit I)
    (limit.cone (tupleDiagram I)) (limit.isLimit (tupleDiagram I)) a

private def sourceFiber :
    {z : T ⟶ D (carrier I : Type) // z ≫ map 2 2 (b I) = point baseValue baseCubic} := by
  refine ⟨carrierPoint I baseValue factorValue baseCubic factorCubic compat, ?_⟩
  apply hom_ext Base 2 2
  intro j
  rw [Category.assoc, map_coord, ← Category.assoc, carrierPoint, lift_coord, rawCoord_base]
  exact (show point baseValue baseCubic ≫ coord Base 2 2 j = (↾fun _ ↦ baseValue j) from
    lift_coord Base 2 2 _ _ j).symm

private def factorFamily (i : I) :
    {z : T ⟶ D Factor // z ≫ tupleArrows I i = point baseValue baseCubic} :=
  ⟨point (factorValue i) (factorCubic i),
    tupleLegCondition I baseValue factorValue baseCubic factorCubic compat i⟩

private theorem forward_read (i : I) (j : Fin 2) :
    (((fiberEquiv I (point baseValue baseCubic)
      (sourceFiber I baseValue factorValue baseCubic factorCubic compat) i).val ≫
      coord Factor 2 2 j) PUnit.unit) = factorValue i j := by
  change (carrierPoint I baseValue factorValue baseCubic factorCubic compat ≫
    map 2 2 (p I i) ≫ coord Factor 2 2 j) PUnit.unit = _
  rw [map_coord, ← Category.assoc, carrierPoint, lift_coord, rawCoord_π]
  rfl

private theorem inverse_read (i : I) (j : Fin 2) :
    ((((fiberEquiv I (point baseValue baseCubic)).symm
      (factorFamily I baseValue factorValue baseCubic factorCubic compat)).val ≫
      coord (carrier I : Type) 2 2 j ≫ (p I i).hom) PUnit.unit) = factorValue i j := by
  let s := limit.cone (tupleDiagram I)
  let hs : IsLimit s := limit.isLimit _
  let t : T ⟶ s.pt := WidePullbackCone.IsLimit.lift hs (point baseValue baseCubic)
    (fun i ↦ point (factorValue i) (factorCubic i))
    (tupleLegCondition I baseValue factorValue baseCubic factorCubic compat)
  change ((t ≫ (comparison I).inv) ≫
    coord (carrier I : Type) 2 2 j ≫ (p I i).hom) PUnit.unit = _
  have hcomp : (comparison I).inv ≫ map 2 2 (p I i) = WidePullbackCone.π s i :=
    widePullbackRingIso_inv_π 2 2 (f I) (b I) (p I) (condition I) (carrierLimit I) s hs i
  have hleg : t ≫ WidePullbackCone.π s i = point (factorValue i) (factorCubic i) :=
    WidePullbackCone.IsLimit.lift_π hs _ _ _ i
  have hcoord : coord (carrier I : Type) 2 2 j ≫ (p I i).hom =
      map 2 2 (p I i) ≫ coord Factor 2 2 j := (map_coord 2 2 (p I i) j).symm
  rw [Category.assoc, hcoord, ← Category.assoc (comparison I).inv, hcomp,
    ← Category.assoc t, hleg, point_read]

private def values (b : Bool) (i : Fin 3) (j : Fin 2) : Factor :=
  if b then ![![4, 12], ![12, 20], ![20, 28]] i j else ![![4, 20], ![12, 20], ![20, 28]] i j
private def four (_ : Fin 2) : Base := 4
private theorem fourWords : ∀ i j l, four i * four j * four l = 0 := by decide
private theorem factorWords : ∀ b i j l m, values b i j * values b i l * values b i m = 0 :=
  by decide
private theorem sameBase : ∀ b i j, quotient (values b i j) = four j := by decide

/-- The forward map reads both chosen lifts in all three factors, at the same base point. -/
example (b : Bool) (i : Fin 3) (j : Fin 2) :
    (((fiberEquiv (Fin 3) (point four fourWords)
      (sourceFiber (Fin 3) four (values b) fourWords (factorWords b) (sameBase b)) i).val ≫
      coord Factor 2 2 j) PUnit.unit) = values b i j :=
  forward_read (Fin 3) four (values b) fourWords (factorWords b) (sameBase b) i j

private def reconstructed (b : Bool) : T ⟶ D (carrier (Fin 3) : Type) :=
  ((fiberEquiv (Fin 3) (point four fourWords)).symm
    (factorFamily (Fin 3) four (values b) fourWords (factorWords b) (sameBase b))).val

example (b : Bool) (i : Fin 3) (j : Fin 2) :
    (reconstructed b ≫ coord (carrier (Fin 3) : Type) 2 2 j ≫ (p (Fin 3) i).hom)
      PUnit.unit = values b i j :=
  inverse_read (Fin 3) four (values b) fourWords (factorWords b) (sameBase b) i j

private def mixed (b : Bool) : Factor :=
  (reconstructed b ≫ coord (carrier (Fin 3) : Type) 2 2 0 ≫ (p (Fin 3) 0).hom) PUnit.unit *
    (reconstructed b ≫ coord (carrier (Fin 3) : Type) 2 2 1 ≫ (p (Fin 3) 0).hom) PUnit.unit

/-- The inverse retains the chosen lift: the mixed quadratic in the first factor
is 16 for one choice and 48 for the other. -/
example : mixed false = 16 ∧ mixed true = 48 := by
  have h (b : Bool) : mixed b = values b 0 0 * values b 0 1 := by
    unfold mixed reconstructed
    rw [inverse_read, inverse_read]
  rw [h false, h true]
  decide

private def emptyValue (j : Fin 2) : Base := ![2, 6] j
private theorem emptyWords : ∀ i j l, emptyValue i * emptyValue j * emptyValue l = 0 :=
  by decide
private abbrev emptyBase := point emptyValue emptyWords
private abbrev emptyEquiv := fiberEquiv (Fin 0) emptyBase
private abbrev emptyFamily :
    ∀ i : Fin 0, {x : T ⟶ D Factor // x ≫ tupleArrows (Fin 0) i = emptyBase} :=
  fun i ↦ i.elim0

/-- The empty family yields the unique point of the fiber over the supplied nonzero base. -/
example : Unique {z : T ⟶ D (carrier (Fin 0) : Type) // z ≫ map 2 2 (b (Fin 0)) = emptyBase} :=
  { default := emptyEquiv.symm emptyFamily
    uniq := fun _ ↦ emptyEquiv.injective (funext fun i ↦ i.elim0) }

example (j : Fin 2) :
    (((emptyEquiv.symm emptyFamily).val ≫ map 2 2 (b (Fin 0)) ≫ coord Base 2 2 j) PUnit.unit) =
      emptyValue j := by
  let s : WidePullbackCone (tupleArrows (Fin 0)) := limit.cone (tupleDiagram (Fin 0))
  let hs : IsLimit s := limit.isLimit (tupleDiagram (Fin 0))
  let t : T ⟶ s.pt := WidePullbackCone.IsLimit.lift hs emptyBase
    (fun i ↦ (emptyFamily i).val) (fun i ↦ (emptyFamily i).property)
  change ((t ≫ (comparison (Fin 0)).inv) ≫ map 2 2 (b (Fin 0)) ≫ coord Base 2 2 j)
    PUnit.unit = _
  have hb : (comparison (Fin 0)).inv ≫ map 2 2 (b (Fin 0)) = s.base :=
    widePullbackRingIso_inv_base 2 2 (f (Fin 0)) (b (Fin 0)) (p (Fin 0))
      (condition (Fin 0)) (carrierLimit (Fin 0)) s hs
  have ht : t ≫ s.base = emptyBase := WidePullbackCone.IsLimit.lift_base hs emptyBase _ _
  rw [Category.assoc, ← Category.assoc (comparison (Fin 0)).inv, hb, ← Category.assoc t, ht,
    point_read]

end HigherTupleBaseFiberTests
