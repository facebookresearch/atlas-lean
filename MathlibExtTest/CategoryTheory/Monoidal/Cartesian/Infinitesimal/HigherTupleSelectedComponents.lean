/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelectedComponents
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectedOverlap
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
The selected edge `0 → 1` joins two occurrences of label zero, while block two is isolated.
The two components carry tuples with different nonzero quadratic words over the common base
`(8,8)` modulo `16`. Both tuples satisfy the cubic word equations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleSelectedComponentsTest

open HigherTupleWidePullbackFactorFamilyTests (Base Factor T D ringArrows arrows cone limiting
  point_coord mixed)
open HigherTupleWidePullbackSelectedOverlapTests (patch patchCone patchLimit commonPoint
  patchFactor factorValues sameBase)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev I := Fin 3
private def edges (a b : I) : Prop := a = 0 ∧ b = 1
private abbrev overlap (a b : I) (_ : edges a b) := cone ↥(patch a ∩ patch b)
private abbrev overlapLimit (a b : I) (h : edges a b) : IsLimit (overlap a b h) := limiting _

private abbrev lmap (a b : I) (h : edges a b) :=
  widePullbackTupleFactorMap (ringArrows (patch a))
    (fun j : (patch a ∩ patch b : Set I) ↦ (⟨j.val, j.property.1⟩ : patch a))
    2 2 (patchCone a) (overlap a b h) (overlapLimit a b h)
private abbrev rmap (a b : I) (h : edges a b) :=
  widePullbackTupleFactorMap (ringArrows (patch b))
    (fun j : (patch a ∩ patch b : Set I) ↦ (⟨j.val, j.property.2⟩ : patch b))
    2 2 (patchCone b) (overlap a b h) (overlapLimit a b h)

private abbrev Occ (i : I) := {a : I // i ∈ patch a}
private abbrev Cmp (i : I) := Relation.EqvGen.setoid (fun a b : Occ i ↦ edges a.val b.val)
private abbrev cls (i a : I) (h : i ∈ patch a) : Quotient (Cmp i) := Quotient.mk _ ⟨a, h⟩
private abbrev atZero (a : I) : patch a := ⟨0, Or.inl rfl⟩
private abbrev c₀ (a : I) := cls 0 a (atZero a).property

example : c₀ 0 = c₀ 1 := Quotient.sound (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)

private theorem mark (i : I) {a b : Occ i} (h : (Cmp i).r a b) : (a.val = 2) ↔ (b.val = 2) := by
  change Relation.EqvGen _ a b at h
  induction h with
  | rel a b he =>
    rw [he.1, he.2]
    decide
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

example : c₀ 0 ≠ c₀ 2 := fun h ↦
  (by decide : (0 : I) ≠ 2) ((mark 0 (Quotient.exact h)).mpr rfl)

private def pick (a : I) : I := if a = 2 then 2 else 0
private def points (a : I) : T ⟶ (patchCone a).pt :=
  WidePullbackCone.IsLimit.lift (patchLimit a) commonPoint (fun _ ↦ patchFactor (pick a))
    (fun _ ↦ sameBase (pick a))

private theorem overBase (a : I) : points a ≫ (patchCone a).base = commonPoint :=
  WidePullbackCone.IsLimit.lift_base (patchLimit a) _ _ _
private theorem pointLeg (a : I) (i : patch a) :
    points a ≫ (patchCone a).π i = patchFactor (pick a) :=
  WidePullbackCone.IsLimit.lift_π (patchLimit a) _ _ _ _

private theorem agrees (a b : I) (e : edges a b) :
    points a ≫ lmap a b e = points b ≫ rmap a b e := by
  obtain ⟨rfl, rfl⟩ := e
  apply WidePullbackCone.IsLimit.hom_ext (overlapLimit 0 1 ⟨rfl, rfl⟩)
  · simp only [lmap, rmap, Category.assoc, widePullbackTupleFactorMap_base]
    exact (overBase 0).trans (overBase 1).symm
  · intro i
    simp only [lmap, rmap, Category.assoc, widePullbackTupleFactorMap_π]
    exact (pointLeg 0 ⟨i.val, i.property.1⟩).trans
      (pointLeg 1 ⟨i.val, i.property.2⟩).symm

private abbrev family : {p : (∀ a, T ⟶ (patchCone a).pt) //
    (∀ a, p a ≫ (patchCone a).base = commonPoint) ∧
    ∀ a b (e : edges a b), p a ≫ lmap a b e = p b ≫ rmap a b e} :=
  ⟨points, overBase, agrees⟩

private abbrev comparison := wideTupleComponentChoicesEquiv (ringArrows I) 2 2 patch patchCone
  patchLimit edges overlap overlapLimit commonPoint

private theorem quadratic (a : I) : mixed (patchFactor a) =
    factorValues a 0 * factorValues a 1 := by
  simp only [mixed, point_coord]

private theorem forward (a : I) : mixed (comparison family 0 (c₀ a)).val =
    factorValues (pick a) 0 * factorValues (pick a) 1 := by
  change mixed (points a ≫ (patchCone a).π (atZero a)) = _
  rw [pointLeg, quadratic]

example : mixed (comparison family 0 (c₀ 0)).val = 320 ∧
    mixed (comparison family 0 (c₀ 1)).val = 320 ∧
    mixed (comparison family 0 (c₀ 2)).val = 192 :=
  ⟨(forward 0).trans (by decide), (forward 1).trans (by decide), (forward 2).trans (by decide)⟩

private def choices (i : I) : Quotient (Cmp i) →
    {p : T ⟶ D Factor // p ≫ map 2 2 (ringArrows I i) = commonPoint} :=
  Quotient.lift (fun a : Occ i ↦ ⟨patchFactor (pick a.val), sameBase (pick a.val)⟩) (by
    intro a b h
    apply Subtype.ext
    simp only [pick, mark i h])

private theorem inverseLeg (a : I) : (comparison.symm choices).val a ≫
    (patchCone a).π (atZero a) = patchFactor (pick a) := by
  change WidePullbackCone.IsLimit.lift (patchLimit a) commonPoint
    (fun i ↦ (choices i.val (cls i.val a i.property)).val)
    (fun i ↦ (choices i.val (cls i.val a i.property)).property) ≫ (patchCone a).π (atZero a) = _
  exact WidePullbackCone.IsLimit.lift_π (patchLimit a) _ _ _ _

private theorem backward (a : I) : mixed ((comparison.symm choices).val a ≫
    (patchCone a).π (atZero a)) = factorValues (pick a) 0 * factorValues (pick a) 1 := by
  rw [inverseLeg, quadratic]

example : mixed ((comparison.symm choices).val 0 ≫ (patchCone 0).π (atZero 0)) = 320 ∧
    mixed ((comparison.symm choices).val 1 ≫ (patchCone 1).π (atZero 1)) = 320 ∧
    mixed ((comparison.symm choices).val 2 ≫ (patchCone 2).π (atZero 2)) = 192 :=
  ⟨(backward 0).trans (by decide), (backward 1).trans (by decide), (backward 2).trans (by decide)⟩

example (a : I) (word : Fin 3 → Fin 2) :
    (∏ i, (comparison.symm choices).val a ≫ (patchCone a).π (atZero a) ≫
      coord Factor 2 2 (word i)) = 0 := by
  simp only [← Category.assoc]
  rw [inverseLeg a]
  exact prod_coord Factor 2 2 (patchFactor (pick a)) word

example : ((points 2 ≫ (patchCone 2).base) ≫ coord Base 2 2 0) PUnit.unit = (8 : Base) := by
  rw [overBase, point_coord]
  rfl

/-! Each block in the incomplete family contains only label zero. -/

private abbrev partialBlock (_ : I) : Set I := {i | i = 0}
private abbrev partialPiece (a : I) := cone (partialBlock a)
private abbrev partialEdge (a b : I) (_ : edges a b) := cone ↥(partialBlock a ∩ partialBlock b)
private abbrev partialCmp (i : I) :=
  Relation.EqvGen.setoid (fun a b : {a : I // i ∈ partialBlock a} ↦ edges a.val b.val)

private theorem noIncident {i : I} (h : i ≠ 0) (c : Quotient (partialCmp i)) : False := by
  induction c using Quotient.inductionOn with
  | _ a => exact h a.property

example : ∀ a : I, (2 : I) ∉ partialBlock a := fun _ h ↦ (by decide : (2 : I) ≠ 0) h
example : IsEmpty (Quotient (partialCmp 2)) := ⟨noIncident (by decide)⟩

private def partialChoices (i : I) (c : Quotient (partialCmp i)) :
    {p : T ⟶ D Factor // p ≫ map 2 2 (ringArrows I i) = commonPoint} :=
  if h : i = 0 then ⟨patchFactor 2, sameBase 2⟩ else (noIncident h c).elim

private abbrev partialComparison := wideTupleComponentChoicesEquiv (ringArrows I) 2 2
  partialBlock partialPiece (fun _ ↦ limiting _) edges partialEdge (fun _ _ _ ↦ limiting _)
  commonPoint

private abbrev recovered := (partialComparison.symm partialChoices).val 0

example : ((recovered ≫ (partialPiece 0).base) ≫ coord Base 2 2 0) PUnit.unit = (8 : Base) ∧
    mixed (recovered ≫ (partialPiece 0).π ⟨0, rfl⟩) = 192 := by
  let legs (i : partialBlock 0) := (partialChoices i.val (Quotient.mk _ ⟨0, i.property⟩)).val
  let over (i : partialBlock 0) : legs i ≫ arrows (partialBlock 0) i = commonPoint :=
    (partialChoices i.val (Quotient.mk _ ⟨0, i.property⟩)).property
  let native := WidePullbackCone.IsLimit.lift (limiting (partialBlock 0)) commonPoint legs over
  change ((native ≫ (partialPiece 0).base) ≫ coord Base 2 2 0) PUnit.unit = _ ∧
    mixed (native ≫ (partialPiece 0).π ⟨0, rfl⟩) = _
  constructor
  · have hb : native ≫ (partialPiece 0).base = commonPoint :=
      WidePullbackCone.IsLimit.lift_base (limiting (partialBlock 0)) _ _ _
    rw [hb, point_coord]
    rfl
  · have hp : native ≫ (partialPiece 0).π ⟨0, rfl⟩ = legs ⟨0, rfl⟩ :=
      WidePullbackCone.IsLimit.lift_π (limiting (partialBlock 0)) _ _ _ _
    rw [hp]
    change mixed (patchFactor 2) = _
    exact (quadratic 2).trans (by decide)

end HigherTupleSelectedComponentsTest
