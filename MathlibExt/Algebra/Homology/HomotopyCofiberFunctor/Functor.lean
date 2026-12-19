/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Basic
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# The homotopy-cofiber arrow functor for arbitrary shapes

The strict block maps preserve identities and composition, so the native
cofiber objects form a functor on the arrow category for every complex
shape. The target inclusion is a natural transformation. An arrow
isomorphism induces an actual isomorphism of the native cofiber complexes.

Where every index has a predecessor, the functor agrees with the existing
cofiber functor. No homotopy-equivalence or quasi-isomorphism assertion at
an unpaired boundary index is needed for this functorial construction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' F'' G'' : HomologicalComplex C c}

@[simp]
theorem mapArrowHomAnyShape_id (φ : F ⟶ G) [HasHomotopyCofiber φ] :
    mapArrowHomAnyShape (𝟙 (Arrow.mk φ)) = 𝟙 (homotopyCofiber φ) := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (c.next i) i hi
    · simp
    · simp
  · apply ext_from_X' φ i hi
    simp

/-- Strict cofiber maps preserve composition for every shape. -/
@[reassoc]
theorem mapArrowHomAnyShape_comp {φ : F ⟶ G} {ψ : F' ⟶ G'} {θ : F'' ⟶ G''}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] [HasHomotopyCofiber θ]
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) (b : Arrow.mk ψ ⟶ Arrow.mk θ) :
    mapArrowHomAnyShape (a ≫ b) = mapArrowHomAnyShape a ≫ mapArrowHomAnyShape b := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (c.next i) i hi
    · simp [HomologicalComplex.comp_f, Category.assoc]
    · simp [HomologicalComplex.comp_f, Category.assoc]
  · apply ext_from_X' φ i hi
    simp [HomologicalComplex.comp_f, Category.assoc]

/-- The strict cofiber map is additive in its arrow-square data. -/
theorem mapArrowHomAnyShape_add {φ : F ⟶ G} {ψ : F' ⟶ G'}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
    (a b : Arrow.mk φ ⟶ Arrow.mk ψ) :
    mapArrowHomAnyShape (a + b) = mapArrowHomAnyShape a + mapArrowHomAnyShape b := by
  ext i
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (c.next i) i hi
    · simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    · simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  · apply ext_from_X' φ i hi
    simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]

/-- A strict arrow isomorphism gives a native cofiber isomorphism without
any predecessor condition on the indexing shape. -/
def mapArrowIsoAnyShape {φ : F ⟶ G} {ψ : F' ⟶ G'}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
    (a : Arrow.mk φ ≅ Arrow.mk ψ) : homotopyCofiber φ ≅ homotopyCofiber ψ where
  hom := mapArrowHomAnyShape a.hom
  inv := mapArrowHomAnyShape a.inv
  hom_inv_id := by
    rw [← mapArrowHomAnyShape_comp, a.hom_inv_id, mapArrowHomAnyShape_id]
  inv_hom_id := by
    rw [← mapArrowHomAnyShape_comp, a.inv_hom_id, mapArrowHomAnyShape_id]

@[simp]
theorem mapArrowIsoAnyShape_hom {φ : F ⟶ G} {ψ : F' ⟶ G'}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    (mapArrowIsoAnyShape a).hom = mapArrowHomAnyShape a.hom := rfl

@[simp]
theorem mapArrowIsoAnyShape_inv {φ : F ⟶ G} {ψ : F' ⟶ G'}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    (mapArrowIsoAnyShape a).inv = mapArrowHomAnyShape a.inv := rfl

/-- The native target inclusion commutes with the cofiber arrow isomorphism. -/
@[reassoc (attr := simp)]
theorem inr_mapArrowIsoAnyShape_hom {φ : F ⟶ G} {ψ : F' ⟶ G'}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ] (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    inr φ ≫ (mapArrowIsoAnyShape a).hom = a.hom.right ≫ inr ψ :=
  inr_mapArrowHomAnyShape a.hom

/-- The isomorphism specializes to the canonical predecessor-based
isomorphism when the latter is available. -/
theorem mapArrowIsoAnyShape_eq_mapArrowIso {φ : F ⟶ G} {ψ : F' ⟶ G'}
    [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
    (hc : ∀ j, ∃ i, c.Rel i j) (a : Arrow.mk φ ≅ Arrow.mk ψ) :
    mapArrowIsoAnyShape a = mapArrowIso φ ψ hc a := by
  apply Iso.ext
  exact mapArrowHomAnyShape_eq_mapArrowHom hc a.hom

end HomologicalComplex.homotopyCofiber

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]

/-- The native homotopy-cofiber objects with strict block maps, for every
complex shape and with no predecessor assumption. -/
def homotopyCofiberFunctorAnyShape : Arrow (HomologicalComplex C c) ⥤ HomologicalComplex C c where
  obj φ := homotopyCofiber φ.hom
  map {φ ψ} a := homotopyCofiber.mapArrowHomAnyShape a
  map_id φ := homotopyCofiber.mapArrowHomAnyShape_id φ.hom
  map_comp a b := homotopyCofiber.mapArrowHomAnyShape_comp a b

instance : (homotopyCofiberFunctorAnyShape (C := C) (c := c)).Additive where
  map_add a b := homotopyCofiber.mapArrowHomAnyShape_add a b

/-- The target includes naturally into the arbitrary-shape cofiber functor. -/
def homotopyCofiberInrAnyShape :
    (Arrow.rightFunc : Arrow (HomologicalComplex C c) ⥤ _) ⟶
      homotopyCofiberFunctorAnyShape (C := C) (c := c) where
  app φ := homotopyCofiber.inr φ.hom
  naturality {φ ψ} a := (homotopyCofiber.inr_mapArrowHomAnyShape a).symm

@[simp]
theorem homotopyCofiberFunctorAnyShape_obj (φ : Arrow (HomologicalComplex C c)) :
    (homotopyCofiberFunctorAnyShape (C := C) (c := c)).obj φ = homotopyCofiber φ.hom := rfl

@[simp]
theorem homotopyCofiberFunctorAnyShape_map {φ ψ : Arrow (HomologicalComplex C c)} (a : φ ⟶ ψ) :
    (homotopyCofiberFunctorAnyShape (C := C) (c := c)).map a =
      homotopyCofiber.mapArrowHomAnyShape a := rfl

@[simp]
theorem homotopyCofiberInrAnyShape_app (φ : Arrow (HomologicalComplex C c)) :
    (homotopyCofiberInrAnyShape (C := C) (c := c)).app φ = homotopyCofiber.inr φ.hom := rfl

/-- Where the predecessor-based functor is defined, the new functor has
the same actual objects and maps through an identity-component isomorphism. -/
def homotopyCofiberFunctorAnyShapeNatIso (hc : ∀ j, ∃ i, c.Rel i j) :
    homotopyCofiberFunctorAnyShape (C := C) (c := c) ≅ homotopyCofiberFunctor hc :=
  NatIso.ofComponents (fun φ => Iso.refl (homotopyCofiber φ.hom)) (fun a => by
    simpa only [homotopyCofiberFunctorAnyShape_map, homotopyCofiberFunctor_map,
      Iso.refl_hom, Category.comp_id, Category.id_comp] using
      homotopyCofiber.mapArrowHomAnyShape_eq_mapArrowHom hc a)

end HomologicalComplex
