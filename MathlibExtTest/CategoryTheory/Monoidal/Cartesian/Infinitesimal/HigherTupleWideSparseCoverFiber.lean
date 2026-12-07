/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
The blocks `{0,1}`, `{0}`, and `{0}` are connected along `0 → 1 → 2`.
The end blocks share label `0` but have no selected overlap. Label `2` is omitted,
and can be filled by either `(40,56)` or `(56,24)` over `(8,8)` modulo `16`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackSparseExtensionFiberTests

open HigherTupleWidePullbackFactorFamilyTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def family (a : Fin 3) : Set (Fin 3) := {i | i = 0 ∨ (a = 0 ∧ i = 1)}
private def step (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
private abbrev blockCone (a : Fin 3) := cone (family a)
private abbrev blockLimit (a : Fin 3) := limiting (family a)

private def commonValues : Fin 2 → Base := ![8, 8]
private def factorValues : Fin 3 → Fin 2 → Factor := ![![8, 40], ![24, 40], ![40, 56]]
private theorem commonCubic : ∀ i j k, commonValues i * commonValues j * commonValues k = 0 :=
  by decide
private theorem factorCubic : ∀ a i j k,
    factorValues a i * factorValues a j * factorValues a k = 0 := by decide
private abbrev commonPoint := point commonValues commonCubic
private abbrev patchFactor (i : Fin 3) := point (factorValues i) (factorCubic i)

private theorem sameBase (i : Fin 3) : patchFactor i ≫ map 2 2 ringArrow = commonPoint := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((patchFactor i ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_coord, point_coord]
  exact (by decide : ∀ i j, quotient (factorValues i j) = commonValues j) i j

private def given (a : Fin 3) : T ⟶ (blockCone a).pt :=
  WidePullbackCone.IsLimit.lift (blockLimit a) commonPoint
    (fun i ↦ patchFactor i.val) (fun i ↦ sameBase i.val)

private theorem givenBase (a : Fin 3) : given a ≫ (blockCone a).base = commonPoint :=
  WidePullbackCone.IsLimit.lift_base (blockLimit a) _ _ _

private theorem givenFactor (a : Fin 3) (i : family a) :
    given a ≫ (blockCone a).π i = patchFactor i.val :=
  WidePullbackCone.IsLimit.lift_π (blockLimit a) _ _ _ i

private theorem omittedTwo : ¬ ∃ a, (2 : Fin 3) ∈ family a := by
  rintro ⟨a, h | ⟨_, h⟩⟩
  · exact (by decide : (2 : Fin 3) ≠ 0) h
  · exact (by decide : (2 : Fin 3) ≠ 1) h

private theorem one_at_zero (a : Fin 3) (h : (1 : Fin 3) ∈ family a) : a = 0 := by
  rcases h with h | ⟨h, _⟩
  · exact ((by decide : (1 : Fin 3) ≠ 0) h).elim
  · exact h

private theorem familyConnected (i : Fin 3) (a b : {a : Fin 3 // i ∈ family a}) :
    Relation.EqvGen (fun c d : {c : Fin 3 // i ∈ family c} ↦ step c.val d.val) a b := by
  fin_cases i
  · let center : {a : Fin 3 // (0 : Fin 3) ∈ family a} := ⟨1, Or.inl rfl⟩
    have walk (c : {a : Fin 3 // (0 : Fin 3) ∈ family a}) :
        Relation.EqvGen (fun c d : {a : Fin 3 // (0 : Fin 3) ∈ family a} ↦ step c.val d.val)
          c center := by
      obtain ⟨c, hc⟩ := c
      fin_cases c
      · exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact .refl _
      · exact .symm _ _ (.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    exact .trans _ _ _ (walk a) (.symm _ _ (walk b))
  · have h : a = b := Subtype.ext
      ((one_at_zero a.val a.property).trans (one_at_zero b.val b.property).symm)
    rw [h]
    exact .refl _
  · exact (omittedTwo ⟨a.val, a.property⟩).elim

private abbrev edgeConeOnly (a b : Fin 3) (_ : step a b) := cone ↥(family a ∩ family b)
private abbrev edgeLim (a b : Fin 3) (e : step a b) : IsLimit (edgeConeOnly a b e) := limiting _
private abbrev edgeLeftOnly (a b : Fin 3) (e : step a b) :=
  widePullbackTupleFactorMap (ringArrows (family a))
    (fun i : (family a ∩ family b : Set (Fin 3)) ↦ (⟨i.val, i.property.1⟩ : family a))
    2 2 (blockCone a) (edgeConeOnly a b e) (edgeLim a b e)
private abbrev edgeRightOnly (a b : Fin 3) (e : step a b) :=
  widePullbackTupleFactorMap (ringArrows (family b))
    (fun i : (family a ∩ family b : Set (Fin 3)) ↦ (⟨i.val, i.property.2⟩ : family b))
    2 2 (blockCone b) (edgeConeOnly a b e) (edgeLim a b e)

private theorem edgeExtensionAgreement (a b : Fin 3) (e : step a b) :
    given a ≫ edgeLeftOnly a b e = given b ≫ edgeRightOnly a b e := by
  apply WidePullbackCone.IsLimit.hom_ext (edgeLim a b e)
  · simp only [edgeLeftOnly, edgeRightOnly, Category.assoc, widePullbackTupleFactorMap_base]
    exact (givenBase a).trans (givenBase b).symm
  · intro i
    simp only [edgeLeftOnly, edgeRightOnly, Category.assoc, widePullbackTupleFactorMap_π]
    exact (givenFactor a ⟨i.val, i.property.1⟩).trans
      (givenFactor b ⟨i.val, i.property.2⟩).symm

example : (0 : Fin 3) ∈ family 0 ∩ family 2 ∧ ¬ step 0 2 :=
  ⟨⟨Or.inl rfl, Or.inl rfl⟩, by unfold step; decide⟩

private abbrev omitted := {i : Fin 3 // ¬ ∃ a, i ∈ family a}
private abbrev missing : omitted := ⟨2, omittedTwo⟩
private abbrev choices := ∀ i : omitted,
  {z : T ⟶ D Factor // z ≫ map 2 2 (ringArrows (Fin 3) i.val) = commonPoint}
private abbrev classification := widePullbackTupleSparseExtensionFiberEquiv
  (ringArrows (Fin 3)) 2 2 family blockCone commonPoint given givenBase full fullLimit
  step edgeConeOnly edgeLim familyConnected edgeExtensionAgreement blockLimit

private def otherValues : Fin 2 → Factor := ![56, 24]
private theorem otherCubic : ∀ i j k, otherValues i * otherValues j * otherValues k = 0 := by decide
private abbrev otherPoint := point otherValues otherCubic

private theorem otherBase : otherPoint ≫ map 2 2 ringArrow = commonPoint := by
  apply hom_ext Base 2 2
  intro j
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  rw [Category.assoc, map_coord, ← Category.assoc]
  change quotient ((otherPoint ≫ coord Factor 2 2 j) PUnit.unit) = _
  rw [point_coord, point_coord]
  exact (by decide : ∀ i, quotient (otherValues i) = commonValues i) j

private def picked (alternate : Bool) : choices := fun _ ↦
  if alternate then ⟨otherPoint, otherBase⟩ else ⟨patchFactor 2, sameBase 2⟩
private abbrev extended (alternate : Bool) := (classification.symm (picked alternate)).val

private theorem readMissing (alternate : Bool) :
    extended alternate ≫ full.π 2 = (picked alternate missing).val := by
  change sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone commonPoint given
    givenBase full fullLimit (picked alternate) ≫ full.π 2 = _
  rw [sparseExtensionLift, WidePullbackCone.IsLimit.lift_π, sparseExtensionLeg,
    dite_eq_right omittedTwo]

private theorem readCovered (alternate : Bool) (i : Fin 3) (hi : ∃ a, i ∈ family a) :
    extended alternate ≫ full.π i = patchFactor i := by
  change sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone commonPoint given
    givenBase full fullLimit (picked alternate) ≫ full.π i = _
  rw [sparseExtensionLift, WidePullbackCone.IsLimit.lift_π, sparseExtensionLeg, dite_eq_left hi]
  exact givenFactor (Classical.choose hi) ⟨i, Classical.choose_spec hi⟩

example : mixed (extended false ≫ full.π 2) = 192 ∧ mixed (extended true ≫ full.π 2) = 320 := by
  rw [readMissing false, readMissing true]
  change mixed (patchFactor 2) = 192 ∧ mixed otherPoint = 320
  simp only [mixed, point_coord]
  decide

example (alternate : Bool) : mixed (extended alternate ≫ full.π 0) = 320 := by
  rw [readCovered alternate 0 ⟨0, Or.inl rfl⟩]
  simp only [mixed, point_coord]
  decide

example (alternate : Bool) : ∀ j,
    ((extended alternate ≫ full.base) ≫ coord Base 2 2 j) PUnit.unit = (8 : Base) := by
  intro j
  change ((sparseExtensionLift (ringArrows (Fin 3)) 2 2 family blockCone commonPoint given
    givenBase full fullLimit (picked alternate) ≫ full.base) ≫ coord Base 2 2 j) PUnit.unit = _
  rw [sparseExtensionLift, WidePullbackCone.IsLimit.lift_base, point_coord]
  exact (by decide : ∀ i, commonValues i = 8) j

private abbrev restriction (a : Fin 3) :=
  widePullbackTupleFactorMap (ringArrows (Fin 3)) (Subtype.val : family a → Fin 3)
    2 2 full (blockCone a) (blockLimit a)

private def independentExtension : Subtype (fun z : T ⟶ full.pt ↦
    (z ≫ full.base = commonPoint) ∧ (∀ a, Eq (z ≫ restriction a) (given a))) := by
  let z := WidePullbackCone.IsLimit.lift fullLimit commonPoint patchFactor sameBase
  refine ⟨z, WidePullbackCone.IsLimit.lift_base fullLimit _ _ _, fun a ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (blockLimit a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, givenBase]
    exact WidePullbackCone.IsLimit.lift_base fullLimit _ _ _
  · intro i
    rw [Category.assoc, widePullbackTupleFactorMap_π]
    exact (WidePullbackCone.IsLimit.lift_π fullLimit _ _ _ i.val).trans
      (givenFactor a i).symm

example : (((classification independentExtension) missing).val ≫ coord Factor 2 2 0)
    PUnit.unit = 40 := by
  change ((WidePullbackCone.IsLimit.lift fullLimit commonPoint patchFactor sameBase ≫ full.π 2) ≫
    coord Factor 2 2 0) PUnit.unit = _
  rw [WidePullbackCone.IsLimit.lift_π, point_coord]
  decide

end HigherTupleWidePullbackSparseExtensionFiberTests
