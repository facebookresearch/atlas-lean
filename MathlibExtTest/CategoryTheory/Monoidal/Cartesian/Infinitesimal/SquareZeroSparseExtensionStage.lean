/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroSparseExtensionStage
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSparseExtension
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideSparseExtension
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamilyTests
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
Boolean negation swaps bases `4` and `12` and the two nonzero omitted lifts `(4,4)` and
`(12,8)`. It also swaps the prescribed block restrictions, not just the omitted coordinate.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals
open scoped AddMonObj RingObj

namespace SquareZeroSparseExtensionStageTest

open SquareZeroWideFactorFamilyTests (A F I D proj f arrows W select disk disk_coord)
open SquareZeroWideSparseExtensionTests (blocks edges block inter left right overlap connected
  omitted value sq alternative altSq alt_block)

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev g : Bool ⟶ Bool := ↾Bool.not
private def baseValue (b : Bool) : A := if b then 12 else 4
private theorem baseSq (b : Bool) : baseValue b * baseValue b = 0 := by cases b <;> decide
private def omittedValue (b : Bool) : A := alternative b 2
private def stageBase : Bool ⟶ D A := ↾fun b ↦ (disk (baseValue b) (baseSq b)) PUnit.unit

private def factor (v : Bool → A) (hv : ∀ b, v b * v b = 0) : Bool ⟶ D F :=
  ↾fun b ↦ (disk (baseValue b, v b) (Prod.ext (baseSq b) (hv b))) PUnit.unit

private theorem baseRead (b : Bool) : (stageBase ≫ ι A) b = baseValue b :=
  ConcreteCategory.congr_hom (disk_coord _ _) PUnit.unit

private theorem factorRead (v : Bool → A) (hv : ∀ b, v b * v b = 0) (b : Bool) :
    (factor v hv ≫ ι F) b = (baseValue b, v b) :=
  ConcreteCategory.congr_hom (disk_coord _ _) PUnit.unit

private theorem factorOver (v : Bool → A) (hv : ∀ b, v b * v b = 0) :
    factor v hv ≫ map proj = stageBase := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, map_ι, ← Category.assoc]
  apply ConcreteCategory.hom_ext
  intro b
  change ((factor v hv ≫ ι F) b).1 = (stageBase ≫ ι A) b
  rw [factorRead, baseRead]

private def stageLift {J : Type} (s : J → I) (v : Bool → J → A)
    (hv : ∀ b j, v b j * v b j = 0) : Bool ⟶ W s :=
  WidePullback.lift (arrows := arrows s) stageBase
    (fun j ↦ factor (fun b ↦ v b j) (fun b ↦ hv b j))
    (fun j ↦ factorOver (fun b ↦ v b j) (fun b ↦ hv b j))

private theorem stageLiftBase {J : Type} (s : J → I) (v : Bool → J → A)
    (hv : ∀ b j, v b j * v b j = 0) : stageLift s v hv ≫ WidePullback.base (arrows s) = stageBase :=
  WidePullback.lift_base _ _ _ _

private theorem stageLiftLeg {J : Type} (s : J → I) (v : Bool → J → A)
    (hv : ∀ b j, v b j * v b j = 0) (j : J) : stageLift s v hv ≫ WidePullback.π (arrows s) j =
      factor (fun b ↦ v b j) (fun b ↦ hv b j) := WidePullback.lift_π _ _ _ _ j

private abbrev points (a : I) := stageLift (block a) (fun _ j ↦ value j.val) (fun _ j ↦ sq j.val)
private theorem overBase (a : I) : points a ≫ WidePullback.base (arrows (block a)) = stageBase :=
  stageLiftBase _ _ _

private theorem agree (a b : I) (e : edges a b) :
    letI := overlap a b e
    points a ≫ select (block a) (left a b) = points b ≫ select (block b) (right a b) := by
  let := overlap a b e
  apply WidePullback.hom_ext (arrows (inter a b))
  · intro j
    simp only [select, Category.assoc, WidePullback.lift_π, stageLiftLeg]
  · simp only [select, Category.assoc, WidePullback.lift_base, stageLiftBase]

private def source : {z : Bool ⟶ W (id : I → I) //
    z ≫ WidePullback.base (arrows id) = stageBase ∧
      ∀ a, z ≫ select id (block a) = points a} := by
  refine ⟨stageLift id alternative altSq, stageLiftBase _ _ _, fun a ↦ ?_⟩
  apply WidePullback.hom_ext (arrows (block a))
  · intro j
    simp only [select, Category.assoc, WidePullback.lift_π, stageLiftLeg]
    apply firstOrderInfinitesimals.hom_ext
    apply ConcreteCategory.hom_ext
    intro b
    rw [factorRead, factorRead, alt_block b a j]
  · simp only [select, Category.assoc, WidePullback.lift_base, stageLiftBase]

private abbrev here := diskWideSparseExtensionFiberEquiv f blocks points stageBase
  overBase edges overlap connected agree
private theorem movedBase (a : I) :
    (g ≫ points a) ≫ WidePullback.base (arrows (block a)) = g ≫ stageBase := by
  rw [Category.assoc, overBase a]
private theorem movedAgree (a b : I) (e : edges a b) :
    letI := overlap a b e
    (g ≫ points a) ≫ select (block a) (left a b) =
      (g ≫ points b) ≫ select (block b) (right a b) := by
  let := overlap a b e
  rw [Category.assoc, Category.assoc, agree a b e]
private abbrev there := diskWideSparseExtensionFiberEquiv f blocks (fun a ↦ g ≫ points a)
  (g ≫ stageBase) movedBase edges overlap connected movedAgree

private def moveExtension (z : {z : Bool ⟶ W (id : I → I) //
    z ≫ WidePullback.base (arrows id) = stageBase ∧
      ∀ a, z ≫ select id (block a) = points a}) :
    {z : Bool ⟶ W (id : I → I) // z ≫ WidePullback.base (arrows id) = g ≫ stageBase ∧
      ∀ a, z ≫ select id (block a) = g ≫ points a} :=
  ⟨g ≫ z.val, by rw [Category.assoc, z.property.1], fun a ↦ by rw [Category.assoc, z.property.2]⟩

private abbrev Omitted := {i : I // ¬ ∃ a, i ∈ blocks a}
private abbrev Choices (base : Bool ⟶ D A) := ∀ _ : Omitted,
  {z : Bool ⟶ D F // z ≫ map proj = base}
private def moveChoices (c : Choices stageBase) : Choices (g ≫ stageBase) :=
  fun i ↦ ⟨g ≫ (c i).val, by rw [Category.assoc, (c i).property]⟩

private theorem forwardRaw (b : Bool) :
    ((source.val ≫ WidePullback.π (arrows id) 2) ≫ ι F) b = (baseValue b, omittedValue b) := by
  unfold source
  rw [stageLiftLeg]
  exact factorRead _ _ b

example (b : Bool) :
    (((there (moveExtension source) omitted).val ≫ ι F) b) = (baseValue (!b), omittedValue (!b)) ∧
    (((moveChoices (here source) omitted).val ≫ ι F) b) = (baseValue (!b), omittedValue (!b)) := by
  constructor
  · change ((source.val ≫ WidePullback.π (arrows id) 2) ≫ ι F) (!b) = _
    exact forwardRaw (!b)
  · change ((source.val ≫ WidePullback.π (arrows id) 2) ≫ ι F) (!b) = _
    exact forwardRaw (!b)

private def choices : Choices stageBase := fun _ ↦
  ⟨factor omittedValue (fun b ↦ altSq b 2), factorOver omittedValue (fun b ↦ altSq b 2)⟩

private theorem inverseRaw (b : Bool) :
    (((here.symm choices).val ≫ WidePullback.π (arrows id) 2) ≫ ι F) b =
      (baseValue b, omittedValue b) := by
  change ((extensionLift f blocks points stageBase overBase choices ≫
    WidePullback.π (arrows id) 2) ≫ ι F) b = _
  unfold extensionLift
  rw [WidePullback.lift_π, extensionLeg, dite_eq_right omitted.property]
  exact factorRead omittedValue (fun c ↦ altSq c 2) b

example (b : Bool) :
    ((((there.symm (moveChoices choices)).val ≫ WidePullback.π (arrows id) 2) ≫ ι F) b) =
      (baseValue (!b), omittedValue (!b)) ∧
    ((((moveExtension (here.symm choices)).val ≫ WidePullback.π (arrows id) 2) ≫ ι F) b) =
      (baseValue (!b), omittedValue (!b)) := by
  constructor
  · change ((extensionLift f blocks (fun a ↦ g ≫ points a) (g ≫ stageBase) movedBase
      (moveChoices choices) ≫ WidePullback.π (arrows id) 2) ≫ ι F) b = _
    unfold extensionLift
    rw [WidePullback.lift_π, extensionLeg, dite_eq_right omitted.property]
    exact factorRead omittedValue (fun c ↦ altSq c 2) (!b)
  · change (((here.symm choices).val ≫ WidePullback.π (arrows id) 2) ≫ ι F) (!b) = _
    exact inverseRaw (!b)

example : (((there.symm (moveChoices choices)).val ≫ WidePullback.base (arrows id)) ≫ ι A)
    false = 12 := by
  change ((extensionLift f blocks (fun a ↦ g ≫ points a) (g ≫ stageBase) movedBase
    (moveChoices choices) ≫ WidePullback.base (arrows id)) ≫ ι A) false = _
  unfold extensionLift
  rw [WidePullback.lift_base]
  exact baseRead true

example : ((((there.symm (moveChoices choices)).val ≫ select id (block 0)) ≫
    WidePullback.π (arrows (block 0)) ⟨0, Or.inl rfl⟩) ≫ ι F) false = (12, 12) := by
  rw [Category.assoc (there.symm (moveChoices choices)).val]
  have hp : select id (block 0) ≫ WidePullback.π (arrows (block 0)) ⟨0, Or.inl rfl⟩ =
      WidePullback.π (arrows id) 0 := WidePullback.lift_π _ _ _ _ _
  rw [hp]
  change ((extensionLift f blocks (fun a ↦ g ≫ points a) (g ≫ stageBase) movedBase
    (moveChoices choices) ≫ WidePullback.π (arrows id) 0) ≫ ι F) false = _
  have included : ∃ a, (0 : I) ∈ blocks a := ⟨0, Or.inl rfl⟩
  unfold extensionLift
  rw [WidePullback.lift_π, extensionLeg, dite_eq_left included, Category.assoc g, stageLiftLeg]
  exact factorRead (fun _ ↦ value 0) (fun _ ↦ sq 0) true

example : there (moveExtension source) = moveChoices (here source) :=
  (diskWideSparseExtensionFiberEquiv_precomp f blocks points stageBase overBase
    edges overlap connected agree g).1 source

example : there.symm (moveChoices choices) = moveExtension (here.symm choices) :=
  (diskWideSparseExtensionFiberEquiv_precomp f blocks points stageBase overBase
    edges overlap connected agree g).2 choices

end SquareZeroSparseExtensionStageTest
