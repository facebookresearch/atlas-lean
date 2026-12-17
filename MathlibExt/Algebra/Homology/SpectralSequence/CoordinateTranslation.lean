/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationHomology
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Tactic

/-! # Coordinate translation of native spectral sequences

Each page is restricted along the inverse translation. Native restriction homology
and the original successor isomorphism determine the translated successor isomorphism.
At the translated position `p+t`, the differential still has vector `(r,1-r)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- Coordinate translation of all native pages with their original differential vectors. -/
def coordinateTranslate (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t : ℤ × ℤ) : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀ where
  page r hr := coordinateTranslatePage (E.page r hr) t
  iso r r' p hrr' hr :=
    coordinateTranslateHomologyIso (E.page r hr) t p ≪≫
      E.iso r r' (p - t) hrr' hr

@[simp]
theorem coordinateTranslate_page
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r) :
    (coordinateTranslate E t).page r hr = coordinateTranslatePage (E.page r hr) t := rfl

@[simp]
theorem coordinateTranslate_iso_hom
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ((coordinateTranslate E t).iso r r' p hrr' hr).hom =
      (coordinateTranslateHomologyIso (E.page r hr) t p).hom ≫
        (E.iso r r' (p - t) hrr' hr).hom := rfl

/-- The original component of a translated spectral sequence at an arbitrary coordinate. -/
def coordinateTranslateXIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r := by omega) :
    ((coordinateTranslate E t).page r hr).X p ≅ (E.page r hr).X (p - t) :=
  coordinateTranslatePageAtIso (E.page r hr) t p

/-- Translation of an actual native spectral-sequence morphism. -/
def coordinateTranslateMap
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t : ℤ × ℤ) : coordinateTranslate E t ⟶ coordinateTranslate F t where
  hom r hr := coordinateTranslatePageMap (f.hom r hr) t
  comm r r' p hrr' hr := by
    change HomologicalComplex.homologyMap (coordinateTranslatePageMap (f.hom r hr) t) p ≫
        ((coordinateTranslateHomologyIso (F.page r hr) t p).hom ≫
          (F.iso r r' (p - t) hrr' hr).hom) =
      ((coordinateTranslateHomologyIso (E.page r hr) t p).hom ≫
        (E.iso r r' (p - t) hrr' hr).hom) ≫ (f.hom r' (by omega)).f (p - t)
    rw [← Category.assoc, coordinateTranslateHomologyIso_naturality, Category.assoc,
      f.comm r r' (p - t) hrr' hr, ← Category.assoc]

@[simp]
theorem coordinateTranslateMap_hom
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r) :
    (coordinateTranslateMap f t).hom r hr = coordinateTranslatePageMap (f.hom r hr) t := rfl

@[simp]
theorem coordinateTranslateMap_id
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t : ℤ × ℤ) :
    coordinateTranslateMap (𝟙 E) t = 𝟙 (coordinateTranslate E t) := by
  apply SpectralSequence.hom_ext
  intro r hr
  rfl

@[simp]
theorem coordinateTranslateMap_comp
    {E F G : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (g : F ⟶ G) (t : ℤ × ℤ) :
    coordinateTranslateMap (f ≫ g) t =
      coordinateTranslateMap f t ≫ coordinateTranslateMap g t := by
  apply SpectralSequence.hom_ext
  intro r hr
  rfl

/-- The actual translation functor on native spectral sequences. -/
def coordinateTranslateFunctor (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t : ℤ × ℤ) :
    SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀ ⥤
      SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀ where
  obj E := coordinateTranslate E t
  map f := coordinateTranslateMap f t
  map_id E := coordinateTranslateMap_id E t
  map_comp f g := coordinateTranslateMap_comp f g t

@[reassoc (attr := simp)]
theorem coordinateTranslateMap_component
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) (r : ℤ) (hr : r₀ ≤ r) :
    ((coordinateTranslateMap f t).hom r hr).f p ≫
        (coordinateTranslateXIso F t p r hr).hom =
      (coordinateTranslateXIso E t p r hr).hom ≫ (f.hom r hr).f (p - t) :=
  coordinateTranslatePageAtIso_naturality (f.hom r hr) t p

/-- The original cohomological differential is retained at translated coordinates. -/
theorem coordinateTranslate_cohomological_d
    (E : CohomologicalSpectralSequence C r₀) (t p : ℤ × ℤ)
    (r : ℤ) (hr : r₀ ≤ r) :
    ((coordinateTranslate E t).page r hr).d (p + t) (p + t + (r, 1 - r)) =
      (coordinateTranslatePageXIso (E.page r hr) t p).hom ≫
        (E.page r hr).d p (p + (r, 1 - r)) ≫
          (coordinateTranslatePageXIso (E.page r hr) t (p + (r, 1 - r))).inv := by
  simpa only [add_assoc, add_comm t (r, 1 - r)] using
    coordinateTranslatePage_d (E.page r hr) t p (p + (r, 1 - r))

end CategoryTheory.SpectralSequence
