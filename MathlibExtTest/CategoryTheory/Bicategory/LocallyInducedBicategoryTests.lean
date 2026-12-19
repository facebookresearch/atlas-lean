/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Bicategory.LocallyInducedBicategory
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Actual two-cells in a locally induced bicategory

The constant functor from the one-object category of additive natural numbers to
`Cat` sends every source arrow to the identity functor on that same category.
The induced bicategory nevertheless retains distinct source arrows. Between any
pair of them it contains the natural transformations whose components are natural
numbers. These two-cells are neither unique nor necessarily invertible.

The examples compare literal wrapped natural transformations, complete comparison
isomorphisms, and horizontal composition with addition of their components.
-/

open CategoryTheory CategoryTheory.Bicategory
open CategoryTheory.Bicategory.LocallyInducedBicategory
open scoped CategoryTheory.Prod

namespace MathlibExtTest.LocallyInducedBicategoryTests

abbrev C := SingleObj (Multiplicative ℕ)
abbrev star : C := SingleObj.star (Multiplicative ℕ)

def F : C ⥤ Cat.{0, 0} := (Functor.const C).obj (Cat.of C)
def P : LocallyDiscrete C ⥤ᵖ Cat.{0, 0} := F.toPseudofunctor'
abbrev D := LocallyInducedBicategory P

attribute [local instance] LocallyInducedBicategory.bicategory LocallyInducedBicategory.strict

abbrev o : D := star
abbrev E := evaluationFunctor P o o
abbrev H := compositionFunctor P o o o
abbrev EP := evaluationPseudofunctor P

def arrow (n : ℕ) : o ⟶ o := Multiplicative.ofAdd n

/-- Central elements of the target monoid give actual natural endomorphisms. -/
def shift (n : ℕ) : 𝟭 C ⟶ 𝟭 C where
  app _ := Multiplicative.ofAdd n
  naturality _ _ f := by
    change n + f.toAdd = f.toAdd + n
    exact Nat.add_comm n f.toAdd

/-- No equality of the two original source arrows is needed. -/
def cell (n : ℕ) (f g : o ⟶ o) : f ⟶ g := (shift n).toCatHom₂

example (n : ℕ) : F.map (X := star) (Y := star) (Multiplicative.ofAdd n) = (𝟭 C).toCatHom := rfl

example (f : o ⟶ o) : value P f = (𝟭 C).toCatHom := rfl

example (m n : ℕ) : arrow m ≫ arrow n = arrow (n + m) := rfl

example : (𝟙 o : o ⟶ o) = arrow 0 := rfl

example : arrow 2 ≠ arrow 3 := by
  change (2 : ℕ) ≠ 3
  decide

example : value P (arrow 2) = value P (arrow 3) := rfl

example (n : ℕ) (f g : o ⟶ o) :
    (cell n f g).toNatTrans.app star = Multiplicative.ofAdd n := rfl

theorem cell_injective (f g : o ⟶ o) : Function.Injective (fun n => cell n f g) := by
  intro m n h
  exact congrArg (fun η : f ⟶ g => (η.toNatTrans.app star).toAdd) h

example : ∃ η θ : arrow 2 ⟶ arrow 3, η ≠ θ := by
  refine ⟨cell 0 _ _, cell 1 _ _, ?_⟩
  intro h
  have h01 : (0 : ℕ) = 1 := cell_injective _ _ h
  exact (by decide : (0 : ℕ) ≠ 1) h01

theorem cell_zero (f : o ⟶ o) : cell 0 f f = 𝟙 f := by
  apply Cat.Hom₂.ext
  ext X
  rfl

theorem cell_comp (m n : ℕ) (f g h : o ⟶ o) :
    cell m f g ≫ cell n g h = cell (n + m) f h := by
  apply Cat.Hom₂.ext
  ext X
  rfl

/-- A component equal to one cannot have an additive inverse in the target. -/
theorem cell_one_no_right_inverse (f g : o ⟶ o) (κ : g ⟶ f) :
    cell 1 f g ≫ κ ≠ 𝟙 f := by
  intro h
  have h0 := congrArg (fun η : f ⟶ f => (η.toNatTrans.app star).toAdd) h
  change (κ.toNatTrans.app star).toAdd + 1 = 0 at h0
  exact Nat.succ_ne_zero _ h0

example : ¬ IsIso (cell 1 (arrow 2) (arrow 3)) := by
  intro h
  exact cell_one_no_right_inverse _ _ (inv (cell 1 (arrow 2) (arrow 3)))
    (IsIso.hom_inv_id _)

example {f g : o ⟶ o} (η : f ⟶ g) : E.map η = η := rfl

example {f g : o ⟶ o} (η : f ⟶ g) : EP.map₂ η = η := rfl

example (f : o ⟶ o) : EP.map f = (𝟭 C).toCatHom := rfl

example (n : ℕ) (f g : o ⟶ o) : E.map (cell n f g) = (shift n).toCatHom₂ := rfl

/-- The specified inverse hom map retains the original transformation, not a choice. -/
example (f g : o ⟶ o) (δ : (𝟭 C).toCatHom ⟶ (𝟭 C).toCatHom) :
    (evaluationFullyFaithful P o o).preimage (X := f) (Y := g) δ = δ := rfl

example (f g : o ⟶ o) (δ : (𝟭 C).toCatHom ⟶ (𝟭 C).toCatHom) :
    E.map ((evaluationFullyFaithful P o o).preimage (X := f) (Y := g) δ) = δ :=
  (evaluationFullyFaithful P o o).map_preimage (X := f) (Y := g) δ

example {f g : o ⟶ o} (η : f ⟶ g) :
    (evaluationFullyFaithful P o o).preimage (E.map η) = η :=
  (evaluationFullyFaithful P o o).preimage_map η

example (n : ℕ) :
    (evaluationFullyFaithful P o o).preimage (X := arrow 2) (Y := arrow 3)
      ((shift n).toCatHom₂) = cell n (arrow 2) (arrow 3) := rfl

/-- Both directions of each native comparison reduce to the identity transformation. -/
theorem identity_cap : identityCap P o = Iso.refl ((𝟭 C).toCatHom) := by
  rfl

theorem composition_cap (f g : o ⟶ o) :
    compositionCap P f g = Iso.refl ((𝟭 C).toCatHom) := by
  rfl

example : EP.mapId o = P.mapId (discreteObj P o) := rfl

example (f g : o ⟶ o) :
    EP.mapComp f g = P.mapComp (discreteHom P f) (discreteHom P g) := rfl

example (f g : o ⟶ o) :
    (compositionEvaluationIso P o o o).app (f, g) = compositionCap P f g := by
  apply Iso.ext
  rfl

/-- Horizontal composition adds the components of two genuine target two-cells. -/
theorem horizontal_cell (m n : ℕ) (f f' g g' : o ⟶ o) :
    H.map (cell m f f' ×ₘ cell n g g') = cell (n + m) (f ≫ g) (f' ≫ g') := by
  rw [compositionFunctor_map, composition_cap, composition_cap, Iso.refl_hom, Iso.refl_inv]
  refine (Category.id_comp _).trans ((whisker_eq _ (Category.comp_id _)).trans ?_)
  apply Cat.Hom₂.ext
  ext X
  rfl

example :
    H.map (cell 4 (arrow 2) (arrow 3) ×ₘ cell 7 (arrow 3) (arrow 4)) =
      cell 11 (arrow 5) (arrow 7) := horizontal_cell 4 7 _ _ _ _

example (f : o ⟶ o) (g g' : o ⟶ o) (n : ℕ) :
    f ◁ cell n g g' = cell n (f ≫ g) (f ≫ g') := by
  change H.map (𝟙 f ×ₘ cell n g g') = _
  rw [← cell_zero f, horizontal_cell, Nat.add_zero]

example (f f' : o ⟶ o) (g : o ⟶ o) (m : ℕ) :
    cell m f f' ▷ g = cell m (f ≫ g) (f' ≫ g) := by
  change H.map (cell m f f' ×ₘ 𝟙 g) = _
  rw [← cell_zero g, horizontal_cell, Nat.zero_add]

example (f g : o ⟶ o) : H.map (𝟙 (f, g)) = 𝟙 (f ≫ g) := H.map_id (f, g)

example {f f' f'' g g' g'' : o ⟶ o}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    H.map ((η ×ₘ θ) ≫ (η' ×ₘ θ')) = H.map (η ×ₘ θ) ≫ H.map (η' ×ₘ θ') :=
  H.map_comp _ _

example (m n : ℕ) (f g h : o ⟶ o) :
    EP.map₂ (cell m f g ≫ cell n g h) = (shift (n + m)).toCatHom₂ := by
  rw [cell_comp]
  rfl

example {f f' g g' : o ⟶ o} (η : f ⟶ f') (θ : g ⟶ g') :
    f ◁ θ ≫ η ▷ g' = η ▷ g ≫ f' ◁ θ := Bicategory.whisker_exchange η θ

example (f : o ⟶ o) {g g' : o ⟶ o} (θ : g ⟶ g') :
    EP.map₂ (f ◁ θ) =
      (compositionCap P f g).hom ≫ (value P f ◁ θ) ≫ (compositionCap P f g').inv :=
  evaluation_whisker_left P f θ

example {f f' : o ⟶ o} (η : f ⟶ f') (g : o ⟶ o) :
    EP.map₂ (η ▷ g) =
      (compositionCap P f g).hom ≫ (E.map η ▷ value P g) ≫ (compositionCap P f' g).inv :=
  evaluation_whisker_right P η g

/-- Compositor naturality is tested on arbitrary cells, including noninvertible ones. -/
example {f f' g g' : o ⟶ o} (η : f ⟶ f') (θ : g ⟶ g') :
    E.map (H.map (η ×ₘ θ)) ≫ (compositionCap P f' g').hom =
      (compositionCap P f g).hom ≫ ((E.map η ▷ value P g) ≫ (value P f' ◁ θ)) :=
  (compositionEvaluationIso P o o o).hom.naturality (η ×ₘ θ)

example : Bicategory.Strict D := inferInstance

example (f g h : o ⟶ o) :
    (α_ f g h) = eqToIso (C := o ⟶ o) (assoc_eq P f g h) := associatorNatIso_app P f g h

example (f : o ⟶ o) : (λ_ f) = eqToIso (id_comp_eq P f) := leftUnitorNatIso_app P f

example (f : o ⟶ o) : (ρ_ f) = eqToIso (C := o ⟶ o) (comp_id_eq P f) := rightUnitorNatIso_app P f

example (f g h : o ⟶ o) : (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  Bicategory.Strict.assoc f g h

/-- All three factors vary in the naturality square of the chosen associator. -/
example {f f' g g' h h' : o ⟶ o}
    (η : f ⟶ f') (θ : g ⟶ g') (κ : h ⟶ h') :
    (assocLeftFunctor P o o o o).map (η ×ₘ (θ ×ₘ κ)) ≫
        (associatorNatIso P o o o o).hom.app (f', (g', h')) =
      (associatorNatIso P o o o o).hom.app (f, (g, h)) ≫
        (assocRightFunctor P o o o o).map (η ×ₘ (θ ×ₘ κ)) :=
  (associatorNatIso P o o o o).hom.naturality (η ×ₘ (θ ×ₘ κ))

example {f g : o ⟶ o} (η : f ⟶ g) :
    (leftUnitFunctor P o o).map η ≫ (leftUnitorNatIso P o o).hom.app g =
      (leftUnitorNatIso P o o).hom.app f ≫ η :=
  (leftUnitorNatIso P o o).hom.naturality η

example {f g : o ⟶ o} (η : f ⟶ g) :
    (rightUnitFunctor P o o).map η ≫ (rightUnitorNatIso P o o).hom.app g =
      (rightUnitorNatIso P o o).hom.app f ≫ η :=
  (rightUnitorNatIso P o o).hom.naturality η

example (f g h : o ⟶ o) :
    (assocEvaluationLeftIso P o o o o).app (f, (g, h)) =
      compositionCap P (f ≫ g) h ≪≫ whiskerRightIso (compositionCap P f g) (value P h) :=
  assocEvaluationLeftIso_app P (f, (g, h))

example (f g h : o ⟶ o) :
    (assocEvaluationRightIso P o o o o).app (f, (g, h)) =
      compositionCap P f (g ≫ h) ≪≫ whiskerLeftIso (value P f) (compositionCap P g h) :=
  assocEvaluationRightIso_app P (f, (g, h))

example (f g h : o ⟶ o) :
    EP.map₂ (α_ f g h).hom =
      (compositionCap P (f ≫ g) h).hom ≫
        (compositionCap P f g).hom ▷ value P h ≫
        (α_ (value P f) (value P g) (value P h)).hom ≫
        value P f ◁ (compositionCap P g h).inv ≫ (compositionCap P f (g ≫ h)).inv :=
  EP.map₂_associator f g h

end MathlibExtTest.LocallyInducedBicategoryTests
