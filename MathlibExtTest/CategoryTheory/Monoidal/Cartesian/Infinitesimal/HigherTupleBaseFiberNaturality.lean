/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiberNaturality
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleBaseFiber

/-!
# Restricting a nonconstant family in a wide-pullback fiber

The Boolean flip exchanges mixed products `16` and `48` modulo `64`. The base
is fixed in this example. In the empty diagram a separate nonconstant base
is retained after the same restriction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleBaseFiberNaturalityTest

open HigherTupleBaseFiberTests (Base Factor T D quotient f b p condition carrier carrierLimit
  tupleArrows tupleDiagram point point_read sourceFiber factorFamily forward_read)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev fiber {X Y : Type} (leg : X ⟶ Y) {S : Type} (a : S ⟶ Y) :=
  {z : S ⟶ X // z ≫ leg = a}

private def stages {X Y : Type} {leg : X ⟶ Y} (a : Bool → (T ⟶ Y))
    (z : ∀ t, fiber leg (a t)) : fiber leg (↾fun t ↦ a t PUnit.unit) :=
  ⟨↾fun t ↦ (z t).val PUnit.unit,
    ConcreteCategory.ext_apply fun t ↦ ConcreteCategory.congr_hom (z t).property PUnit.unit⟩

private def flip : Bool ⟶ Bool := ↾Bool.not

private def moved {X Y : Type} {leg : X ⟶ Y} {a : Bool ⟶ Y} (z : fiber leg a) :
    fiber leg (flip ≫ a) := ⟨flip ≫ z.val, by rw [Category.assoc, z.property]⟩

private abbrev iso (I : Type) := widePullbackRingIso 2 2 (f I) (b I) (p I) (condition I)
  (carrierLimit I) (limit.cone (tupleDiagram I)) (limit.isLimit (tupleDiagram I))

private abbrev classify (I : Type) (a : Bool ⟶ D Base) :=
  widePullbackRingBaseFiberEquiv 2 2 (f I) (b I) (p I) (condition I) (carrierLimit I)
    (limit.cone (tupleDiagram I)) (limit.isLimit (tupleDiagram I)) a

private def baseValue (_ : Fin 2) : Base := 4
private def val (t : Bool) (i : Fin 2) (j : Fin 2) : Factor :=
  if i = 0 then (if t then ![20, 12] else ![28, 12]) j else ![12, 4] j

private theorem baseWords : ∀ i j l, baseValue i * baseValue j * baseValue l = 0 := by decide
private theorem words : ∀ t i j l m, val t i j * val t i l * val t i m = 0 := by decide
private theorem compat : ∀ t i j, quotient (val t i j) = baseValue j := by decide

private abbrev atBase := point baseValue baseWords
private abbrev base : Bool ⟶ D Base := ↾fun _ ↦ atBase PUnit.unit
private abbrev I := Fin 2

private def source : fiber (map 2 2 (b I)) base :=
  stages (fun _ ↦ atBase) (fun t ↦ sourceFiber I baseValue (val t) baseWords (words t) (compat t))

private def family (i : I) : fiber (tupleArrows I i) base :=
  stages (fun _ ↦ atBase)
    (fun t ↦ factorFamily I baseValue (val t) baseWords (words t) (compat t) i)

private def projected (i : I) : Bool ⟶ D Factor :=
  (classify I (flip ≫ base) (moved source) i).val

private theorem forwardCoord (t : Bool) (j : Fin 2) :
    (projected 0 ≫ coord Factor 2 2 j) t = val (!t) 0 j := by
  have h := widePullbackRingBaseFiberEquiv_apply 2 2 (f I) (b I) (p I) (condition I)
    (carrierLimit I) (limit.cone (tupleDiagram I)) (limit.isLimit (tupleDiagram I))
    (flip ≫ base) (moved source) 0
  unfold projected
  rw [h]
  exact forward_read I baseValue (val (!t)) baseWords (words (!t)) (compat (!t)) 0 j

private def lifted : Bool ⟶ D (carrier I : Type) :=
  ((classify I (flip ≫ base)).symm (fun i ↦ moved (family i))).val

private theorem inverseCoord (t : Bool) (j : Fin 2) :
    (lifted ≫ coord (carrier I : Type) 2 2 j ≫ (p I 0).hom) t = val (!t) 0 j := by
  let s : WidePullbackCone (tupleArrows I) := limit.cone (tupleDiagram I)
  let hs : IsLimit s := limit.isLimit (tupleDiagram I)
  let a := WidePullbackCone.IsLimit.lift hs (flip ≫ base)
    (fun i ↦ (moved (family i)).val) (fun i ↦ (moved (family i)).property)
  have proj : (iso I).inv ≫ map 2 2 (p I 0) = s.π 0 :=
    widePullbackRingIso_inv_π 2 2 (f I) (b I) (p I) (condition I) (carrierLimit I) s hs 0
  have leg : a ≫ s.π 0 = (moved (family 0)).val :=
    WidePullbackCone.IsLimit.lift_π hs _ _ _ 0
  change ((a ≫ (iso I).inv) ≫ coord (carrier I : Type) 2 2 j ≫ (p I 0).hom) t = _
  rw [(map_coord 2 2 (p I 0) j).symm, Category.assoc, ← Category.assoc (iso I).inv,
    proj, ← Category.assoc a, leg]
  exact point_read (val (!t) 0) (words (!t) 0) j

private def mixedForward (t : Bool) : Factor :=
  (projected 0 ≫ coord Factor 2 2 0) t * (projected 0 ≫ coord Factor 2 2 1) t

private def mixedInverse (t : Bool) : Factor :=
  (lifted ≫ coord (carrier I : Type) 2 2 0 ≫ (p I 0).hom) t *
    (lifted ≫ coord (carrier I : Type) 2 2 1 ≫ (p I 0).hom) t

example : mixedForward false = 48 ∧ mixedForward true = 16 := by
  simp only [mixedForward, forwardCoord]
  decide

example : mixedInverse false = 48 ∧ mixedInverse true = 16 := by
  unfold mixedInverse
  rw [inverseCoord false 0, inverseCoord false 1, inverseCoord true 0, inverseCoord true 1]
  decide

private def emptyVal (t : Bool) (j : Fin 2) : Base := (if t then ![2, 6] else ![4, 4]) j
private theorem emptyWords : ∀ t i j l, emptyVal t i * emptyVal t j * emptyVal t l = 0 :=
  by decide
private def emptyBase : Bool ⟶ D Base := ↾fun t ↦ point (emptyVal t) (emptyWords t) PUnit.unit
private abbrev E := Fin 0
private abbrev emptyFamily (i : E) : fiber (tupleArrows E i) (flip ≫ emptyBase) := i.elim0

private def emptyLift : Bool ⟶ D (carrier E : Type) :=
  ((classify E (flip ≫ emptyBase)).symm emptyFamily).val

private theorem emptyCoord (t : Bool) (j : Fin 2) :
    (emptyLift ≫ map 2 2 (b E) ≫ coord Base 2 2 j) t = emptyVal (!t) j := by
  let s : WidePullbackCone (tupleArrows E) := limit.cone (tupleDiagram E)
  let hs : IsLimit s := limit.isLimit (tupleDiagram E)
  let a : Bool ⟶ s.pt := WidePullbackCone.IsLimit.lift hs (flip ≫ emptyBase)
    (fun i ↦ (emptyFamily i).val) (fun i ↦ (emptyFamily i).property)
  have proj : (iso E).inv ≫ map 2 2 (b E) = s.base :=
    widePullbackRingIso_inv_base 2 2 (f E) (b E) (p E) (condition E) (carrierLimit E) s hs
  have leg : a ≫ s.base = flip ≫ emptyBase := WidePullbackCone.IsLimit.lift_base hs _ _ _
  change ((a ≫ (iso E).inv) ≫ map 2 2 (b E) ≫ coord Base 2 2 j) t = _
  rw [Category.assoc, ← Category.assoc (iso E).inv, proj, ← Category.assoc a, leg]
  exact point_read (emptyVal (!t)) (emptyWords (!t)) j

example : (emptyLift ≫ map 2 2 (b E) ≫ coord Base 2 2 0) false = 2 ∧
    (emptyLift ≫ map 2 2 (b E) ≫ coord Base 2 2 0) true = 4 := by
  rw [emptyCoord false 0, emptyCoord true 0]
  decide

end HigherTupleBaseFiberNaturalityTest
