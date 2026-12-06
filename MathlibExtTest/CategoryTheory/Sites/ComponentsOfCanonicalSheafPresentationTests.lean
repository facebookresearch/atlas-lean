/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import MathlibExt.CategoryTheory.Sites.ComponentsOfCanonicalSheafPresentation

/-! # Tests for components of the canonical sheaf presentation -/

namespace CategoryTheory.ComponentsOfCanonicalSheafPresentationTests

open Limits Opposite

private abbrev trivialNat : GrothendieckTopology ℕ := ⊥

private instance : trivialNat.IsLocallyConnectedSite where
  isConnected_of_mem := by
    intro X S hS
    have htop := GrothendieckTopology.bot_covering.mp hS
    subst S
    let anchor := (⊤ : Sieve X).arrows.categoryMk (𝟙 X) trivial
    apply isConnected_of_isTerminal (x := anchor)
    refine IsTerminal.ofUniqueHom (fun arrow ↦ ⟨Over.homMk arrow.obj.hom (Category.comp_id _)⟩) ?_
    intro arrow f
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)

/-- There are two values over zero, one over one, and none over larger objects. Restrictions
include each available value with the same label. -/
private def shrinking : ℕᵒᵖ ⥤ Type where
  obj X := Fin (2 - X.unop)
  map f := TypeCat.ofHom (Fin.castLE (Nat.sub_le_sub_left (leOfHom f.unop) 2))
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

private def F : Sheaf trivialNat (Type 0) := ⟨shrinking, Presheaf.isSheaf_bot shrinking⟩

example : ¬ Nonempty (IsTerminal F) := by
  rintro ⟨h⟩
  let pt := (Sheaf.constantOfConnectedCovers trivialNat).obj (PUnit : Type)
  exact Fin.elim0 ((h.from pt).hom.app (op 2) PUnit.unit : Fin 0)

private def step : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
private def overOne : F.obj.Elements := F.obj.elementsMk (op 1) (0 : Fin 1)
private def overZero : F.obj.Elements := F.obj.elementsMk (op 0) (0 : Fin 2)
private def otherAtZero : F.obj.Elements := F.obj.elementsMk (op 0) (1 : Fin 2)
private def restriction : overOne ⟶ overZero := Functor.Elements.homMk step.op rfl

private abbrev points := Types.constPUnitFunctor.{0} F.obj.Elementsᵒᵖ

private noncomputable abbrev comparison := Sheaf.componentsElementsColimitIso.{0, 0, 0} trivialNat F

private def labels : F ⟶ (Sheaf.constantOfConnectedCovers trivialNat).obj ℕ :=
  ⟨{ app := fun X ↦ TypeCat.ofHom (fun x : Fin (2 - X.unop) ↦ x.val)
     naturality := by
       intro X Y f
       ext x
       rfl }⟩

private noncomputable def readLabel : colimit F.obj ⟶ ℕ :=
  colimit.desc F.obj ⟨ℕ, labels.hom⟩

private theorem readLabel_ι (j : F.obj.Elements) :
    readLabel (colimit.ι F.obj j.obj j.val) = (j.val : Fin (2 - j.obj.unop)).val :=
  ConcreteCategory.congr_hom (colimit.ι_desc (⟨ℕ, labels.hom⟩ : Cocone F.obj) j.obj) j.val

-- The identification is induced by an actual nonidentity restriction in the diagram.
example : comparison.hom (colimit.ι points (op overOne) PUnit.unit) =
    colimit.ι F.obj overZero.obj overZero.val := by
  have h := ConcreteCategory.congr_hom (colimit.w points restriction.op) PUnit.unit
  change colimit.ι points (op overOne) PUnit.unit =
    colimit.ι points (op overZero) PUnit.unit at h
  calc
    _ = comparison.hom (colimit.ι points (op overZero) PUnit.unit) := congrArg comparison.hom h
    _ = _ := Sheaf.componentsElementsColimitIso_hom_ι_apply.{0, 0, 0} trivialNat F (op overZero)

-- The canonical comparison does not identify the two different labels over zero.
example : comparison.hom (colimit.ι points (op overOne) PUnit.unit) ≠
    comparison.hom (colimit.ι points (op otherAtZero) PUnit.unit) := by
  intro h
  rw [Sheaf.componentsElementsColimitIso_hom_ι_apply, Sheaf.componentsElementsColimitIso_hom_ι_apply]
    at h
  have hlabel := congrArg readLabel h
  exact Nat.zero_ne_one
    ((readLabel_ι overOne).symm.trans (hlabel.trans (readLabel_ι otherAtZero)))

-- In the inverse direction, the section over one lands at the zero-labelled point over zero
-- by the same nonidentity restriction in the category of elements.
example : comparison.inv (colimit.ι F.obj overOne.obj overOne.val) =
    colimit.ι points (op overZero) PUnit.unit := by
  have h := ConcreteCategory.congr_hom (colimit.w points restriction.op) PUnit.unit
  change colimit.ι points (op overOne) PUnit.unit =
    colimit.ι points (op overZero) PUnit.unit at h
  apply comparison.toEquiv.injective
  calc
    _ = colimit.ι F.obj overOne.obj overOne.val :=
      ConcreteCategory.congr_hom comparison.inv_hom_id _
    _ = comparison.hom (colimit.ι points (op overOne) PUnit.unit) :=
      (Sheaf.componentsElementsColimitIso_hom_ι_apply.{0, 0, 0} trivialNat F (op overOne)).symm
    _ = _ := congrArg comparison.hom h

-- The one-labelled section over zero lands at the other point class.
example : comparison.inv (colimit.ι F.obj otherAtZero.obj otherAtZero.val) =
    colimit.ι points (op otherAtZero) PUnit.unit := by
  apply comparison.toEquiv.injective
  calc
    _ = colimit.ι F.obj otherAtZero.obj otherAtZero.val :=
      ConcreteCategory.congr_hom comparison.inv_hom_id _
    _ = _ :=
      (Sheaf.componentsElementsColimitIso_hom_ι_apply.{0, 0, 0} trivialNat F (op otherAtZero)).symm

-- The chosen colimit cocone is natural for the actual label morphism of sheaves.
example : (Sheaf.π₀ trivialNat).map labels
      ((Sheaf.componentsElementsColimitCocone.{0, 0, 0} trivialNat F).cocone.ι.app
        (op overOne) PUnit.unit) =
    (Sheaf.componentsElementsColimitCocone.{0, 0, 0} trivialNat
      ((Sheaf.constantOfConnectedCovers trivialNat).obj ℕ)).cocone.ι.app
        (labels.hom.mapElements.op.obj (op overOne)) PUnit.unit :=
  Sheaf.componentsElementsColimitCocone_ι_natural.{0, 0, 0} trivialNat labels (op overOne)

end CategoryTheory.ComponentsOfCanonicalSheafPresentationTests
