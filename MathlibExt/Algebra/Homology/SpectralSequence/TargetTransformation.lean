/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom

/-!
# Natural transformations of spectral-sequence target functors

A natural transformation between homology-preserving functors induces a
natural transformation between their functors on full spectral sequences.
Its pages are the original mapped complex transformations. Naturality of
the canonical homology comparison gives their native successor square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type uI} {F G : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]

/-- Apply a target transformation to every page and original successor
map of a spectral sequence. -/
def mapSpectralSequence (τ : F ⟶ G) (c : ℤ → ComplexShape I) (r₀ : ℤ) :
    F.mapSpectralSequenceFunctor (c := c) (r₀ := r₀) ⟶
      G.mapSpectralSequenceFunctor (c := c) (r₀ := r₀) where
  app X :=
    { hom r hr := (τ.mapHomologicalComplex (c r)).app (X.page r hr)
      comm r r' i hrr' hr := by
        have h := mapHomologyFunctorIso_naturality_transformation (X.page r hr) i F G τ
        change homologyMap ((τ.mapHomologicalComplex (c r)).app (X.page r hr)) i ≫
            (((X.page r hr).sc i).mapHomologyIso G).hom =
          (((X.page r hr).sc i).mapHomologyIso F).hom ≫ τ.app ((X.page r hr).homology i) at h
        simp only [Functor.mapSpectralSequence_iso, Iso.trans_hom, Functor.mapIso_hom]
        rw [← Category.assoc, h, Category.assoc, ← τ.naturality (X.iso r r' i hrr' hr).hom]
        simp only [Category.assoc] }
  naturality f := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (τ.mapHomologicalComplex (c r)).naturality (f.hom r hr)

/-- Each complete page is the original complex transformation. -/
@[simp]
theorem mapSpectralSequence_app_hom (τ : F ⟶ G) (c : ℤ → ComplexShape I) (r₀ : ℤ)
    (X : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    ((τ.mapSpectralSequence c r₀).app X).hom r hr =
      (τ.mapHomologicalComplex (c r)).app (X.page r hr) := rfl

/-- Every term retains the literal original target transformation. -/
@[simp]
theorem mapSpectralSequence_app_hom_f (τ : F ⟶ G) (c : ℤ → ComplexShape I) (r₀ : ℤ)
    (X : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) (i : I) :
    (((τ.mapSpectralSequence c r₀).app X).hom r hr).f i = τ.app ((X.page r hr).X i) := rfl

end CategoryTheory.NatTrans
