/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# Diagrams of spectral sequences from spectral objects

Let `D` be a diagram of spectral objects and `data` a fixed spectral-sequence
recipe. Assume the native missing-neighbor support conditions for every object
of `D`. The spectral sequences and full morphisms associated with `D` form a
diagram, retaining the successor-homology compatibility of every map.

Natural transformations of the original diagrams induce natural transformations
of their spectral-sequence diagrams. Identity and composition use the same
spectral-object maps and the same recipe.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uI uK uJ vJ

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]

/-- A diagram of spectral objects satisfying the support conditions of `data`
gives a diagram of full spectral sequences for the same recipe and page bound. -/
def spectralSequenceDiagram (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    J ⥤ CategoryTheory.SpectralSequence C c r₀ where
  obj j := (D.obj j).spectralSequence data
  map f := (D.map f).spectralSequenceMap data
  map_id j := by
    simpa only [D.map_id] using
      (Hom.spectralSequenceMap_id (X := D.obj j) data)
  map_comp f g := by
    simpa only [D.map_comp] using
      (Hom.spectralSequenceMap_comp (D.map f) (D.map g) data)

/-- Every page component of a diagram arrow is its original spectral-object
page map, with the original integer page number and lower bound. -/
@[simp]
theorem spectralSequenceDiagram_map_hom (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data]
    {i j : J} (f : i ⟶ j) (r : ℤ) (hr : r₀ ≤ r) :
    ((spectralSequenceDiagram data D).map f).hom r hr =
      (D.map f).spectralSequencePageMap data r hr := rfl

/-- A natural transformation of supported spectral-object diagrams gives a
natural transformation of their full spectral-sequence diagrams. Its components
are the original induced spectral-sequence morphisms. -/
def spectralSequenceDiagramMap (data : SpectralSequenceDataCore I c r₀)
    {D E : J ⥤ SpectralObject C I}
    [∀ j, (D.obj j).HasSpectralSequence data]
    [∀ j, (E.obj j).HasSpectralSequence data] (α : D ⟶ E) :
    spectralSequenceDiagram data D ⟶ spectralSequenceDiagram data E where
  app j := (α.app j).spectralSequenceMap data
  naturality {i j} f := by
    change (D.map f).spectralSequenceMap data ≫ (α.app j).spectralSequenceMap data =
      (α.app i).spectralSequenceMap data ≫ (E.map f).spectralSequenceMap data
    simpa only [Hom.spectralSequenceMap_comp] using
      congrArg (fun (g : D.obj i ⟶ E.obj j) => g.spectralSequenceMap data) (α.naturality f)

/-- At every diagram object, the page map of the induced natural transformation
is the page map of its original spectral-object component. -/
@[simp]
theorem spectralSequenceDiagramMap_app_hom (data : SpectralSequenceDataCore I c r₀)
    {D E : J ⥤ SpectralObject C I}
    [∀ j, (D.obj j).HasSpectralSequence data]
    [∀ j, (E.obj j).HasSpectralSequence data] (α : D ⟶ E)
    (j : J) (r : ℤ) (hr : r₀ ≤ r) :
    ((spectralSequenceDiagramMap data α).app j).hom r hr =
      (α.app j).spectralSequencePageMap data r hr := rfl

/-- The identity transformation of a supported spectral-object diagram induces
the identity transformation of its spectral-sequence diagram. -/
@[simp]
theorem spectralSequenceDiagramMap_id (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    spectralSequenceDiagramMap data (𝟙 D) = 𝟙 (spectralSequenceDiagram data D) := by
  apply NatTrans.ext
  funext j
  change (𝟙 (D.obj j)).spectralSequenceMap data = 𝟙 ((D.obj j).spectralSequence data)
  exact Hom.spectralSequenceMap_id data

/-- Vertical composition of diagram transformations induces composition of the
same full spectral-sequence maps, in the original order. -/
@[reassoc, simp]
theorem spectralSequenceDiagramMap_comp (data : SpectralSequenceDataCore I c r₀)
    {D E F : J ⥤ SpectralObject C I}
    [∀ j, (D.obj j).HasSpectralSequence data]
    [∀ j, (E.obj j).HasSpectralSequence data]
    [∀ j, (F.obj j).HasSpectralSequence data] (α : D ⟶ E) (β : E ⟶ F) :
    spectralSequenceDiagramMap data (α ≫ β) =
      spectralSequenceDiagramMap data α ≫ spectralSequenceDiagramMap data β := by
  apply NatTrans.ext
  funext j
  change (α.app j ≫ β.app j).spectralSequenceMap data =
    (α.app j).spectralSequenceMap data ≫ (β.app j).spectralSequenceMap data
  exact Hom.spectralSequenceMap_comp (α.app j) (β.app j) data

end CategoryTheory.Abelian.SpectralObject
