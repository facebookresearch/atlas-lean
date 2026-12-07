/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseRefinement
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWideSparseCoverFiber
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackFactorFamily

/-!
Enlarging a block from `{0}` to `{0,1}` forces the second coordinate at
label 1 to be 32 instead of 16. The value at label 2 is still a free choice.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped RingObj CommRingObj

namespace HigherTupleSparseRefinementTests

open HigherTupleWidePullbackFactorFamilyTests
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev I := Fin 3
private def original (_ : PUnit.{1}) : Set I := {i | i = 0}
private def enlarged (_ : PUnit.{1}) : Set I := {i | i = 0 ∨ i = 1}
private abbrev opiece (a : PUnit.{1}) := cone (original a)
private abbrev npiece (a : PUnit.{1}) := cone (enlarged a)
private abbrev olimp (a : PUnit.{1}) : IsLimit (opiece a) := limiting _
private abbrev nlimp (a : PUnit.{1}) : IsLimit (npiece a) := limiting _
private abbrev givenOld (a : PUnit.{1}) := input (Subtype.val : original a → I) false
private abbrev givenNew (a : PUnit.{1}) := input (Subtype.val : enlarged a → I) false
private theorem givenOldBase (a : PUnit.{1}) : givenOld a ≫ (opiece a).base = basePoint :=
  input_base _ _
private theorem givenNewBase (a : PUnit.{1}) : givenNew a ≫ (npiece a).base = basePoint :=
  input_base _ _
private theorem contained (a : PUnit.{1}) : original a ⊆ enlarged a := fun _ h ↦ Or.inl h

private theorem reflects (a : PUnit.{1}) :
    givenNew a ≫ widePullbackTupleFactorMap (ringArrows (enlarged a))
      (fun i : original a ↦ ⟨i.val, contained a i.property⟩) 2 2
      (npiece a) (opiece a) (olimp a) = givenOld a := by
  apply WidePullbackCone.IsLimit.hom_ext (olimp a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, givenNewBase, givenOldBase]
  · intro i
    rw [Category.assoc, widePullbackTupleFactorMap_π]
    exact (input_factor (Subtype.val : enlarged a → I) false ⟨i.val, contained a i.property⟩).trans
      (input_factor (Subtype.val : original a → I) false i).symm

private abbrev oldRestrict (a : PUnit.{1}) :=
  widePullbackTupleFactorMap (ringArrows I) (Subtype.val : original a → I) 2 2
    full (opiece a) (olimp a)
private abbrev newRestrict (a : PUnit.{1}) :=
  widePullbackTupleFactorMap (ringArrows I) (Subtype.val : enlarged a → I) 2 2
    full (npiece a) (nlimp a)
private abbrev Old := {z : T ⟶ full.pt // z ≫ full.base = basePoint ∧
  ∀ a : PUnit.{1}, z ≫ oldRestrict a = givenOld a}
private abbrev New := {z : T ⟶ full.pt // z ≫ full.base = basePoint ∧
  ∀ a : PUnit.{1}, z ≫ newRestrict a = givenNew a}
private abbrev inclusion : New → Old := widePullbackTupleSparseRefinementMap
  (ringArrows I) 2 2 original enlarged opiece npiece basePoint givenOld givenNew
  full olimp nlimp givenOldBase id contained reflects

private abbrev ambient (bad : Bool) := input (id : I → I) bad
private def oldExtension (bad : Bool) : Old := by
  refine ⟨ambient bad, input_base _ _, fun a ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (olimp a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, givenOldBase]
    exact input_base _ _
  · intro i
    rw [Category.assoc, widePullbackTupleFactorMap_π, input_factor, input_factor]
    have hi : i.val = 0 := i.property
    change factorPoint bad i.val = factorPoint false i.val
    rw [hi]
    rfl

private def newExtension : New := by
  refine ⟨ambient false, input_base _ _, fun a ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (nlimp a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, givenNewBase]
    exact input_base _ _
  · intro i
    rw [Category.assoc, widePullbackTupleFactorMap_π, input_factor, input_factor]
    rfl

/-- The actual inclusion keeps the two-factor prescription and the omitted coordinate. -/
example : (((inclusion newExtension).val ≫ full.π 1) ≫ coord Factor 2 2 1) PUnit.unit = 32 ∧
    (((inclusion newExtension).val ≫ full.π 2) ≫ coord Factor 2 2 0) PUnit.unit = 40 := by
  change ((ambient false ≫ full.π 1) ≫ coord Factor 2 2 1) PUnit.unit = 32 ∧
    ((ambient false ≫ full.π 2) ≫ coord Factor 2 2 0) PUnit.unit = 40
  rw [input_factor, input_factor, point_coord, point_coord]
  decide

example : (((inclusion newExtension).val ≫ oldRestrict PUnit.unit) ≫
    (opiece PUnit.unit).π ⟨0, rfl⟩ ≫ coord Factor 2 2 0) PUnit.unit = 8 := by
  change ((ambient false ≫ oldRestrict PUnit.unit) ≫
    (opiece PUnit.unit).π ⟨0, rfl⟩ ≫ coord Factor 2 2 0) PUnit.unit = 8
  rw [Category.assoc, ← Category.assoc (oldRestrict PUnit.unit),
    widePullbackTupleFactorMap_π, ← Category.assoc, input_factor, point_coord]
  decide

/-- The old extension with value 16 at the newly covered coordinate is excluded. -/
example : oldExtension true ∉ Set.range inclusion := by
  rintro ⟨z, hz⟩
  have eq : z.val = ambient true := congrArg Subtype.val hz
  let i : enlarged PUnit.unit := ⟨1, Or.inr rfl⟩
  have leg := congrArg (fun w : T ⟶ (npiece PUnit.unit).pt ↦ w ≫ (npiece PUnit.unit).π i)
    (z.property.2 PUnit.unit)
  rw [Category.assoc, widePullbackTupleFactorMap_π, eq, input_factor] at leg
  have e : factorPoint true 1 = factorPoint false 1 := leg.trans (input_factor _ _ i)
  have reads := congrArg (fun x : T ⟶ D Factor ↦ (x ≫ coord Factor 2 2 1) PUnit.unit) e
  change (factorPoint true 1 ≫ coord Factor 2 2 1) PUnit.unit =
    (factorPoint false 1 ≫ coord Factor 2 2 1) PUnit.unit at reads
  rw [point_coord, point_coord] at reads
  exact (by decide : (16 : Factor) ≠ 32) reads

private abbrev noEdge (_ _ : PUnit.{1}) : Prop := False
private theorem singletonConnected (blocks : PUnit.{1} → Set I) (i : I)
    (a b : {a : PUnit.{1} // i ∈ blocks a}) :
    Relation.EqvGen (fun x y : {a : PUnit.{1} // i ∈ blocks a} ↦ noEdge x.val y.val) a b := by
  have e : a = b := Subtype.ext (Subsingleton.elim _ _)
  rw [e]
  exact .refl _

private abbrev oldClassification := widePullbackTupleSparseExtensionFiberEquiv
  (ringArrows I) 2 2 original opiece basePoint givenOld givenOldBase full fullLimit
  noEdge (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim) (singletonConnected original)
  (fun _ _ h ↦ h.elim) olimp
private abbrev newClassification := widePullbackTupleSparseExtensionFiberEquiv
  (ringArrows I) 2 2 enlarged npiece basePoint givenNew givenNewBase full fullLimit
  noEdge (fun _ _ h ↦ h.elim) (fun _ _ h ↦ h.elim) (singletonConnected enlarged)
  (fun _ _ h ↦ h.elim) nlimp

private theorem missesTwoOld : ¬∃ a, (2 : I) ∈ original a := by
  rintro ⟨_, h⟩
  exact (by decide : (2 : I) ≠ 0) h
private theorem missesTwoNew : ¬∃ a, (2 : I) ∈ enlarged a := by
  rintro ⟨_, h | h⟩
  · exact (by decide : (2 : I) ≠ 0) h
  · exact (by decide : (2 : I) ≠ 1) h

private def otherLabel (i : I) : I := if i = 2 then 1 else i
private def otherNew : New := by
  refine ⟨input otherLabel false, input_base _ _, fun a ↦ ?_⟩
  apply WidePullbackCone.IsLimit.hom_ext (nlimp a)
  · rw [Category.assoc, widePullbackTupleFactorMap_base, givenNewBase]
    exact input_base _ _
  · intro i
    rw [Category.assoc, widePullbackTupleFactorMap_π, input_factor, input_factor]
    have h : i.val ≠ 2 := by
      rcases i.property with hi | hi
      · exact fun e ↦ (by decide : (0 : I) ≠ 2) (hi.symm.trans e)
      · exact fun e ↦ (by decide : (1 : I) ≠ 2) (hi.symm.trans e)
    simp only [otherLabel, ite_eq_right h]

/-- Both original equivalences read the same still-omitted coordinate, and that
coordinate can take a second value without changing the new block. -/
example :
    (((oldClassification (inclusion newExtension) ⟨2, missesTwoOld⟩).val) ≫
      coord Factor 2 2 0) PUnit.unit = 40 ∧
    (((newClassification otherNew ⟨2, missesTwoNew⟩).val) ≫
      coord Factor 2 2 0) PUnit.unit = 24 ∧
    (((oldClassification (inclusion otherNew) ⟨2, missesTwoOld⟩).val) ≫
      coord Factor 2 2 0) PUnit.unit = 24 := by
  change ((ambient false ≫ full.π 2) ≫ coord Factor 2 2 0) PUnit.unit = 40 ∧
    ((input otherLabel false ≫ full.π 2) ≫ coord Factor 2 2 0) PUnit.unit = 24 ∧
    ((input otherLabel false ≫ full.π 2) ≫ coord Factor 2 2 0) PUnit.unit = 24
  rw [input_factor, input_factor, point_coord, point_coord]
  decide

end HigherTupleSparseRefinementTests
