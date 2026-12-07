/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectedOverlap
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
The blocks `{0,1}`, `{0}`, and `{0,2}` are joined along the edges `0 → 1` and `1 → 2`.
The two end blocks share factor `0`, but no overlap cone for that pair is supplied.
The block points are given independently over `(8,8)` modulo `16`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleWidePullbackSelectedOverlapTests

open HigherTupleWidePullbackFactorFamilyTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private def patch (a : Fin 3) : Set (Fin 3) :=
  {i | i = 0 ∨ (a = 0 ∧ i = 1) ∨ (a = 2 ∧ i = 2)}

private def step (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

private theorem connected (i : Fin 3) (a b : {a : Fin 3 // i ∈ patch a}) :
    Relation.EqvGen (fun c d : {c : Fin 3 // i ∈ patch c} ↦ step c.val d.val) a b := by
  fin_cases i
  · let center : {a : Fin 3 // (0 : Fin 3) ∈ patch a} := ⟨1, Or.inl rfl⟩
    have walk (c : {a : Fin 3 // (0 : Fin 3) ∈ patch a}) :
        Relation.EqvGen (fun c d : {a : Fin 3 // (0 : Fin 3) ∈ patch a} ↦ step c.val d.val)
          c center := by
      obtain ⟨c, hc⟩ := c
      fin_cases c
      · exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact .refl _
      · exact .symm _ _ (.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    exact .trans _ _ _ (walk a) (.symm _ _ (walk b))
  · have eq₀ (c : {a : Fin 3 // (1 : Fin 3) ∈ patch a}) : c.val = 0 := by
      rcases c.property with h | ⟨h, _⟩ | ⟨_, h⟩
      · exact (by decide : (1 : Fin 3) ≠ 0) h |>.elim
      · exact h
      · exact (by decide : (1 : Fin 3) ≠ 2) h |>.elim
    have hab : a = b := Subtype.ext ((eq₀ a).trans (eq₀ b).symm)
    rw [hab]
    exact .refl _
  · have eq₂ (c : {a : Fin 3 // (2 : Fin 3) ∈ patch a}) : c.val = 2 := by
      rcases c.property with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact (by decide : (2 : Fin 3) ≠ 0) h |>.elim
      · exact (by decide : (2 : Fin 3) ≠ 1) h |>.elim
      · exact h
    have hab : a = b := Subtype.ext ((eq₂ a).trans (eq₂ b).symm)
    rw [hab]
    exact .refl _

private theorem patchCover (i : Fin 3) : ∃ a, i ∈ patch a := by
  fin_cases i
  · exact ⟨1, Or.inl rfl⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private abbrev patchCone (a : Fin 3) := cone (patch a)
private abbrev patchLimit (a : Fin 3) := limiting (patch a)
private abbrev edgeCone (a b : Fin 3) (_ : step a b) := cone ↥(patch a ∩ patch b)
private abbrev edgeLimit (a b : Fin 3) (e : step a b) : IsLimit (edgeCone a b e) := limiting _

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

private def supplied (a : Fin 3) : T ⟶ (patchCone a).pt :=
  WidePullbackCone.IsLimit.lift (patchLimit a) commonPoint
    (fun i ↦ patchFactor i.val) (fun i ↦ sameBase i.val)

private theorem suppliedBase (a : Fin 3) : supplied a ≫ (patchCone a).base = commonPoint :=
  WidePullbackCone.IsLimit.lift_base (patchLimit a) _ _ _

private theorem suppliedFactor (a : Fin 3) (i : patch a) :
    supplied a ≫ (patchCone a).π i = patchFactor i.val :=
  WidePullbackCone.IsLimit.lift_π (patchLimit a) _ _ _ i

private abbrev edgeLeft (a b : Fin 3) (e : step a b) :=
  widePullbackTupleFactorMap (ringArrows (patch a))
    (fun i : (patch a ∩ patch b : Set (Fin 3)) ↦ (⟨i.val, i.property.1⟩ : patch a))
    2 2 (patchCone a) (edgeCone a b e) (edgeLimit a b e)
private abbrev edgeRight (a b : Fin 3) (e : step a b) :=
  widePullbackTupleFactorMap (ringArrows (patch b))
    (fun i : (patch a ∩ patch b : Set (Fin 3)) ↦ (⟨i.val, i.property.2⟩ : patch b))
    2 2 (patchCone b) (edgeCone a b e) (edgeLimit a b e)

private theorem edgeAgreement (a b : Fin 3) (e : step a b) :
    supplied a ≫ edgeLeft a b e = supplied b ≫ edgeRight a b e := by
  apply WidePullbackCone.IsLimit.hom_ext (edgeLimit a b e)
  · simp only [edgeLeft, edgeRight, Category.assoc, widePullbackTupleFactorMap_base]
    exact (suppliedBase a).trans (suppliedBase b).symm
  · intro i
    simp only [edgeLeft, edgeRight, Category.assoc, widePullbackTupleFactorMap_π]
    exact (suppliedFactor a ⟨i.val, i.property.1⟩).trans
      (suppliedFactor b ⟨i.val, i.property.2⟩).symm

example : (0 : Fin 3) ∈ patch 0 ∩ patch 2 ∧ ¬ step 0 2 :=
  ⟨⟨Or.inl rfl, Or.inl rfl⟩, by unfold step; decide⟩

private abbrev glued := selectedCoverLift (ringArrows (Fin 3)) 2 2 patch patchCone
  commonPoint supplied suppliedBase patchCover full fullLimit

private theorem gluedFactor (i : Fin 3) : glued ≫ full.π i = patchFactor i := by
  unfold glued selectedCoverLift
  rw [WidePullbackCone.IsLimit.lift_π, selectedCoverLeg]
  exact suppliedFactor _ ⟨i, Classical.choose_spec (patchCover i)⟩

example : mixed (glued ≫ full.π 0) = 320 ∧ mixed (glued ≫ full.π 1) = 448 ∧
    mixed (glued ≫ full.π 2) = 192 := by
  rw [gluedFactor 0, gluedFactor 1, gluedFactor 2]
  simp only [mixed, point_coord]
  decide

example : ∀ j, ((glued ≫ full.base) ≫ coord Base 2 2 j) PUnit.unit = (8 : Base) := by
  intro j
  unfold glued selectedCoverLift
  rw [WidePullbackCone.IsLimit.lift_base, point_coord]
  exact (by decide : ∀ j, commonValues j = 8) j

example : ∃! z : T ⟶ full.pt, z ≫ full.base = commonPoint ∧ ∀ a,
    z ≫ select (Subtype.val : patch a → Fin 3) = supplied a :=
  existsUnique_widePullbackTuple_of_selectedOverlapLimits (ringArrows (Fin 3)) 2 2 patch patchCone
    commonPoint supplied suppliedBase patchCover full fullLimit step edgeCone edgeLimit connected
    edgeAgreement patchLimit

end HigherTupleWidePullbackSelectedOverlapTests
