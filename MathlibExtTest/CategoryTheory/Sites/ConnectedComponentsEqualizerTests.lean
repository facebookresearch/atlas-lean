/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import MathlibExt.CategoryTheory.Sites.ConnectedComponentsEqualizer

/-! # The equalizer obstruction for the two-element group -/

namespace CategoryTheory.ConnectedComponentsEqualizerTests

open Limits Opposite Sheaf

private abbrev G := Multiplicative (ZMod 2)
private abbrev X : (SingleObj G)ᵒᵖ := op (SingleObj.star G)
private abbrev R := regularGroupAction G
private noncomputable abbrev π := π₀ (⊥ : GrothendieckTopology (SingleObj G))

private def flip : G := Multiplicative.ofAdd 1
private abbrev t := regularGroupTranslation flip

private theorem flip_ne_one : flip ≠ 1 := by
  change (1 : ZMod 2) ≠ 0
  decide

private theorem translation_one : t.hom.app X (1 : G) = flip := by
  change (1 : ZMod 2) + 0 = 1
  decide

private theorem translation_flip : t.hom.app X flip = (1 : G) := by
  change (1 : ZMod 2) + 1 = 0
  decide

-- The actual pointwise action swaps the two elements and is not the identity.
example : t.hom.app X (1 : G) = flip ∧ t.hom.app X flip = (1 : G) :=
  ⟨translation_one, translation_flip⟩

private theorem not_fixed (point : G) : point ≠ t.hom.app X point := by
  have bound := ZMod.val_lt (Multiplicative.toAdd point)
  have casesVal : (Multiplicative.toAdd point).val = 0 ∨
      (Multiplicative.toAdd point).val = 1 := by omega
  rcases casesVal with hzero | hone
  · have hpoint : point = 1 := ZMod.val_injective 2 (hzero.trans ZMod.val_zero.symm)
    rw [hpoint, translation_one]
    exact flip_ne_one.symm
  · have hpoint : point = flip :=
      ZMod.val_injective 2 (hone.trans (ZMod.val_one'' (n := 2) (by decide)).symm)
    rw [hpoint, translation_flip]
    exact flip_ne_one

private theorem noEqualizerPoint : IsEmpty ((equalizer (𝟙 R) t).obj.obj X) := by
  refine ⟨fun point ↦ ?_⟩
  let value : G := (equalizer.ι (𝟙 R) t).hom.app X point
  apply not_fixed value
  exact congrArg (fun arrow : equalizer (𝟙 R) t ⟶ R ↦ arrow.hom.app X point)
    (equalizer.condition (𝟙 R) t)

private noncomputable def component (point : G) : π.obj R := colimit.ι R.obj X point

private theorem sameComponent : component flip = component 1 := by
  have eq := ConcreteCategory.congr_hom (colimit.w R.obj (SingleObj.toEnd G flip).asHom.op) (1 : G)
  change component (1 * flip) = component 1 at eq
  simpa only [one_mul] using eq

-- The two induced maps evaluated on the identity class give the two equal component classes.
private theorem identity_readback : π.map (𝟙 R) (component 1) = component 1 := by
  rw [Functor.map_id]
  rfl

private theorem translation_readback : π.map t (component 1) = component flip := by
  have eq := ConcreteCategory.congr_hom (colimit.ι_map t.hom X) (1 : G)
  change π.map t (component 1) = component (t.hom.app X (1 : G)) at eq
  exact eq.trans (congrArg component translation_one)

private noncomputable def anchor : (PUnit : Type) ⟶ π.obj R :=
  TypeCat.ofHom fun _ ↦ component 1

private theorem anchor_condition : anchor ≫ π.map (𝟙 R) = anchor ≫ π.map t :=
  ConcreteCategory.hom_ext _ _ fun _ ↦
    identity_readback.trans (sameComponent.symm.trans translation_readback.symm)

private noncomputable def witness : equalizer (π.map (𝟙 R)) (π.map t) :=
  equalizer.lift anchor anchor_condition PUnit.unit

-- The actual target equalizer contains the displayed component, read through its projection.
example : equalizer.ι (π.map (𝟙 R)) (π.map t) witness = component flip :=
  (ConcreteCategory.congr_hom
    (equalizer.lift_ι anchor anchor_condition) PUnit.unit).trans sameComponent.symm

-- The actual comparison cannot hit that target point: a preimage would have a section
-- representative, and the sheaf equalizer has no such section by the explicit swap.
example : witness ∉ Set.range (equalizerComparison (𝟙 R) t π) := by
  rintro ⟨preimage, _⟩
  change colimit (equalizer (𝟙 R) t).obj at preimage
  obtain ⟨V, point, _⟩ := Types.jointly_surjective' preimage
  obtain rfl : V = X := Subsingleton.elim _ _
  exact noEqualizerPoint.false point

example : ¬ PreservesLimit (parallelPair (𝟙 R) t) π :=
  not_preservesRegularGroupEqualizer flip flip_ne_one

end CategoryTheory.ConnectedComponentsEqualizerTests
