/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeUniversalProperty
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Quivers with one generating Hom object

For an object type `O`, labels `x,y` and simplicial set `X`, the single-Hom quiver has generating
Hom `X` at `x,y` and initial generating Hom objects elsewhere. With an object function `O → C`
fixed, maps from this generating family correspond bijectively to a single map from `X` to the
selected Hom of `C`. The labels may coincide, giving loop generators whose free category contains
all finite words.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.SimplicialQuiver.SingleHom

variable {O : Type u} (x y : O)

/-- For labels `x,y : O` and a simplicial set `X`, the quiver with generating Hom object `X` at
`x,y` and initial generating Hom objects at all other ordered pairs. -/
def quiver (X : SSet.{u}) : Data O := by
  classical
  exact ⟨fun a b => if a = x ∧ b = y then X else ⊥_ SSet.{u}⟩

/-- For labels `x,y` and a simplicial set `X`, the generating Hom of `quiver x y X` at `x,y`
equals `X`. -/
@[simp]
theorem quiver_at (X : SSet.{u}) : (quiver x y X).Hom x y = X := by
  classical
  simp [quiver]

/-- For a simplicial set `X` and labels `a,b` with `¬(a = x ∧ b = y)`, the generating Hom of
`quiver x y X` at `a,b` is the initial simplicial set. -/
theorem quiver_other (X : SSet.{u}) (a b : O) (h : ¬(a = x ∧ b = y)) :
    (quiver x y X).Hom a b = ⊥_ SSet.{u} := by
  classical
  simp [quiver, h]

variable {C : Type v} [EnrichedCategory SSet.{u} C]

/-- For a simplicially enriched category `C`, simplicial set `X`, object function `obj : O → C`
and map `f : X ⟶ obj x ⟶[SSet] obj y`, extend `f` to the generating Hom family by the unique
maps from the other initial Hom objects. -/
def maps (X : SSet.{u}) (obj : O → C) (f : X ⟶ obj x ⟶[SSet.{u}] obj y)
    (a b : O) : (quiver x y X).Hom a b ⟶ obj a ⟶[SSet.{u}] obj b := by
  classical
  by_cases h : a = x ∧ b = y
  · rcases h with ⟨ha, hb⟩
    subst a
    subst b
    exact eqToHom (quiver_at x y X) ≫ f
  · exact eqToHom (quiver_other x y X a b h) ≫ initial.to _

/-- For a simplicially enriched category `C`, simplicial set `X`, object function `obj` and a map
on each generating Hom of `quiver x y X`, restrict the family to a map from `X` to the Hom at
`obj x,obj y`. -/
def restrict (X : SSet.{u}) (obj : O → C)
    (f : ∀ a b : O, (quiver x y X).Hom a b ⟶ obj a ⟶[SSet.{u}] obj b) :
    X ⟶ obj x ⟶[SSet.{u}] obj y :=
  eqToHom (quiver_at x y X).symm ≫ f x y

/-- For an object function `obj` and map `f : X ⟶ obj x ⟶[SSet] obj y`, restriction of its
extension to the generating family returns `f`. -/
@[simp]
theorem restrict_maps (X : SSet.{u}) (obj : O → C)
    (f : X ⟶ obj x ⟶[SSet.{u}] obj y) :
    restrict x y X obj (maps x y X obj f) = f := by
  classical
  simp [restrict, maps]

/-- For an object function `obj` and a map family on the generating Homs of `quiver x y X`,
extending its restriction to the selected Hom returns the entire family. -/
@[simp]
theorem maps_restrict (X : SSet.{u}) (obj : O → C)
    (f : ∀ a b : O, (quiver x y X).Hom a b ⟶ obj a ⟶[SSet.{u}] obj b) :
    maps x y X obj (restrict x y X obj f) = f := by
  classical
  funext a b
  by_cases h : a = x ∧ b = y
  · rcases h with ⟨ha, hb⟩
    subst a
    subst b
    simp [maps, restrict]
  · apply (cancel_epi (eqToIso (quiver_other x y X a b h)).inv).1
    exact initial.hom_ext _ _

/-- For a simplicially enriched category `C`, simplicial set `X` and object function `obj : O →
C`, map families on the single-Hom generating quiver correspond bijectively to maps `X ⟶ obj x
⟶[SSet] obj y`. -/
def mapEquiv (X : SSet.{u}) (obj : O → C) :
    (∀ a b : O, (quiver x y X).Hom a b ⟶ obj a ⟶[SSet.{u}] obj b) ≃
      (X ⟶ obj x ⟶[SSet.{u}] obj y) where
  toFun := restrict x y X obj
  invFun := maps x y X obj
  left_inv := maps_restrict x y X obj
  right_inv := restrict_maps x y X obj

/-- For a simplicially enriched category `C`, simplicial set `X`, object function `obj` and map `f
: X ⟶ obj x ⟶[SSet] obj y`, the interpretation of the single-Hom quiver with that object
function and generating map. -/
def interpretation (X : SSet.{u}) (obj : O → C)
    (f : X ⟶ obj x ⟶[SSet.{u}] obj y) : Interpretation (quiver x y X) C where
  obj := obj
  map := maps x y X obj f

/-- For an object function `obj` and map `f : X ⟶ obj x ⟶[SSet] obj y`, the single-Hom generator
followed by evaluation of its free extension equals `f`, after identifying the generating Hom
with `X`. -/
theorem generator_extend (X : SSet.{u}) (obj : O → C)
    (f : X ⟶ obj x ⟶[SSet.{u}] obj y) :
    eqToHom (quiver_at x y X).symm ≫ generator (quiver x y X) x y ≫
      (interpretation x y X obj f).evalHom x y = f := by
  rw [Interpretation.generator_eval]
  exact restrict_maps x y X obj f

end CategoryTheory.SimplicialQuiver.SingleHom
