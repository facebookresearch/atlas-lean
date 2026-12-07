/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleVertexImage
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
In the three-factor diagram the ordinary maps are surjective, but an admissible
order-two base tuple with a coordinate `2` cannot lift. A different base tuple
has a lift with asymmetric factor coordinates and a surviving mixed quadratic.
-/


noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace HigherTupleVertexImageTests

open higherInfinitesimalsTuple

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Base := ZMod 8
private abbrev Factor := ZMod 16 × ZMod 32
private abbrev T := 𝟙_ Type
private abbrev D (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev reduction := ZMod.castHom (by decide : 8 ∣ 16) Base
private abbrev quotient : Factor →+* Base := (reduction).comp (RingHom.fst _ _)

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
private abbrev tupleCone := widePullbackRingCone 2 2 (f I) (b I) (p I) (condition I)
private abbrev tupleLimit := widePullbackRingIsLimit 2 2 (f I) (b I) (p I) (condition I)
  (carrierLimit I)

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

private def lifted : T ⟶ D (carrier I : Type) :=
  WidePullbackCone.IsLimit.lift (tupleLimit I) (point baseValue baseCubic)
    (fun i ↦ point (factorValue i) (factorCubic i))
    (tupleLegCondition I baseValue factorValue baseCubic factorCubic compat)

private def positiveBase (j : Fin 2) : Base := ![4, 0] j
private def positiveFactor (i : Fin 3) (j : Fin 2) : Factor :=
  ![![(4, 4), (8, 12)], ![(12, 12), (0, 20)], ![(4, 20), (8, 28)]] i j
private theorem baseWords : ∀ i j l, positiveBase i * positiveBase j * positiveBase l = 0 :=
  by decide
private theorem factorWords : ∀ a i j l,
    positiveFactor a i * positiveFactor a j * positiveFactor a l = 0 := by decide
private theorem compatibleValues : ∀ i j, quotient (positiveFactor i j) = positiveBase j :=
  by decide
private abbrev positive := lifted (Fin 3) positiveBase positiveFactor
  baseWords factorWords compatibleValues

/-- The actual tuple cone lifts this compatible family; both the base and all three
factor legs can be read on the native coordinates. -/
example : (∀ j, (positive ≫ map 2 2 (b (Fin 3)) ≫ coord Base 2 2 j) PUnit.unit =
    positiveBase j) ∧ (∀ i j, (positive ≫ map 2 2 (p (Fin 3) i) ≫ coord Factor 2 2 j)
    PUnit.unit = positiveFactor i j) := by
  constructor
  · intro j
    have h : positive ≫ map 2 2 (b (Fin 3)) = point positiveBase baseWords :=
      WidePullbackCone.IsLimit.lift_base (tupleLimit (Fin 3)) _ _ _
    rw [← Category.assoc, h, point_read]
  · intro i j
    have h : positive ≫ map 2 2 (p (Fin 3) i) = point (positiveFactor i) (factorWords i) :=
      WidePullbackCone.IsLimit.lift_π (tupleLimit (Fin 3)) _ _ _ i
    rw [← Category.assoc, h, point_read]

/-- The mixed quadratic read through the first actual factor leg is nonzero. -/
example :
    (positive ≫ map 2 2 (p (Fin 3) 0) ≫ coord Factor 2 2 0) PUnit.unit *
    (positive ≫ map 2 2 (p (Fin 3) 0) ≫ coord Factor 2 2 1) PUnit.unit ≠ 0 := by
  have h : positive ≫ map 2 2 (p (Fin 3) 0) = point (positiveFactor 0) (factorWords 0) :=
    WidePullbackCone.IsLimit.lift_π (tupleLimit (Fin 3)) _ _ _ 0
  rw [← Category.assoc, h, ← Category.assoc, h, point_read, point_read]
  decide

private def excludedValue (j : Fin 2) : Base := ![2, 4] j
private theorem excludedWords : ∀ i j l,
    excludedValue i * excludedValue j * excludedValue l = 0 := by decide
private abbrev excluded := point excludedValue excludedWords

/-- Surjectivity of the ordinary quotient does not lift the admissible base tuple.
The first coordinate of a putative lift would contradict the source cube equation. -/
example : Function.Surjective quotient ∧
    excluded PUnit.unit ∉ Set.range (map 2 2 (b (Fin 3))) := by
  constructor
  · intro a
    obtain ⟨v, hv⟩ := ZMod.castHom_surjective (by decide : 8 ∣ 16) a
    exact ⟨(v, 0), hv⟩
  · rintro ⟨y, hy⟩
    let z := map 2 2 (p (Fin 3) 0) y
    have hz : map 2 2 (f (Fin 3) 0) z = excluded PUnit.unit :=
      let hh : map 2 2 (p (Fin 3) 0) ≫ map 2 2 (f (Fin 3) 0) = map 2 2 (b (Fin 3)) :=
        (tupleCone (Fin 3)).condition 0
      (congrArg (fun g : D (carrier (Fin 3) : Type) ⟶ D Base ↦ g y) hh).trans hy
    have hv : quotient (coord Factor 2 2 0 z) = 2 :=
      (ConcreteCategory.congr_hom (map_coord 2 2 (f (Fin 3) 0) 0) z).symm.trans
        ((congrArg (coord Base 2 2 0) hz).trans (point_read _ _ 0))
    let q : D Factor ⟶ Factor := coord Factor 2 2 0
    have h := prod_coord Factor 2 2 (𝟙 (D Factor)) (fun _ ↦ (0 : Fin 2))
    simp only [Category.id_comp] at h
    change (∏ _ : Fin 3, q) = 0 at h
    rw [Fin.prod_univ_three] at h
    have hc : (q z).1 * (q z).1 * (q z).1 = 0 :=
      congrArg (fun g : D Factor ⟶ Factor ↦ (g z).1) h
    let e := ZMod.finEquiv 16
    have obstruction : ∀ a : Fin 16, e a * e a * e a = 0 → reduction (e a) ≠ 2 := by decide
    have ho := obstruction (e.symm (q z).1)
    rw [e.apply_symm_apply] at ho
    exact ho hc hv

/-- The empty diagram admits an actual lift of each supplied base tuple. -/
example (y : D Base) : ∃ z : D (carrier Empty : Type), map 2 2 (b Empty) z = y := by
  let base : T ⟶ D Base := ↾fun _ ↦ y
  let legs (i : Empty) : T ⟶ D Factor := i.elim
  let w (i : Empty) : legs i ≫ tupleArrows Empty i = base := i.elim
  let z : T ⟶ D (carrier Empty : Type) :=
    WidePullbackCone.IsLimit.lift (tupleLimit Empty) base legs w
  have h : z ≫ map 2 2 (b Empty) = base :=
    WidePullbackCone.IsLimit.lift_base (tupleLimit Empty) base legs w
  exact ⟨z PUnit.unit, ConcreteCategory.congr_hom h PUnit.unit⟩

end HigherTupleVertexImageTests
