/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFunctorMorphisms

/-! # Coefficient transformations of the canonical mapped native spectral sequence

An arbitrary coefficient natural transformation acts through its original
mapped-complex components. The existing homology-comparison naturality and the
original successor isomorphisms prove native spectral-sequence compatibility.
These morphisms also form the corresponding transformation between the actual
target-functor constructions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]

/-- The actual coefficient transformation has the original mapped-complex components. -/
def mapSpectralSequenceNatTrans (τ : F ⟶ G) (E : SpectralSequence C c r₀) :
    F.mapSpectralSequence E ⟶ G.mapSpectralSequence E where
  hom r hr := (τ.mapHomologicalComplex (c r)).app (E.page r hr)
  comm r r' pq hrr' hr := by
    change homologyMap ((τ.mapHomologicalComplex (c r)).app (E.page r hr)) pq ≫
        (((HomologicalComplex.mapHomologyFunctorIso pq G).app (E.page r hr)).hom ≫
          G.map (E.iso r r' pq hrr' hr).hom) =
      (((HomologicalComplex.mapHomologyFunctorIso pq F).app (E.page r hr)).hom ≫
        F.map (E.iso r r' pq hrr' hr).hom) ≫
          τ.app ((E.page r' (by omega)).X pq)
    rw [← Category.assoc, HomologicalComplex.mapHomologyFunctorIso_naturality_transformation]
    simp only [Category.assoc]
    rw [← τ.naturality (E.iso r r' pq hrr' hr).hom]

/-- Every coordinate of the actual coefficient morphism is its original coefficient component. -/
@[simp]
theorem mapSpectralSequenceNatTrans_hom_f (τ : F ⟶ G)
    (E : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((mapSpectralSequenceNatTrans τ E).hom r hr).f pq = τ.app ((E.page r hr).X pq) := rfl

/-- The coefficient morphisms preserve every actual native spectral-sequence morphism. -/
theorem mapSpectralSequenceNatTrans_naturality (τ : F ⟶ G)
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') :
    F.mapSpectralSequenceMap φ ≫ mapSpectralSequenceNatTrans τ E' =
      mapSpectralSequenceNatTrans τ E ≫ G.mapSpectralSequenceMap φ := by
  apply SpectralSequence.hom_ext
  intro r hr
  change (F.mapHomologicalComplex (c r)).map (φ.hom r hr) ≫
      (τ.mapHomologicalComplex (c r)).app (E'.page r hr) =
    (τ.mapHomologicalComplex (c r)).app (E.page r hr) ≫
      (G.mapHomologicalComplex (c r)).map (φ.hom r hr)
  exact (τ.mapHomologicalComplex (c r)).naturality _

/-- The original coefficient transformation induces an actual transformation of native functors. -/
def mapSpectralSequenceFunctorNatTrans (τ : F ⟶ G) :
    F.mapSpectralSequenceFunctor (c := c) (r₀ := r₀) ⟶
      G.mapSpectralSequenceFunctor (c := c) (r₀ := r₀) where
  app E := mapSpectralSequenceNatTrans τ E
  naturality _ _ φ := mapSpectralSequenceNatTrans_naturality τ φ

end CategoryTheory.Functor

