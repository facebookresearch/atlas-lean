/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFunctorCoefficients

/-! # Identity and composition of native coefficient transformations

The actual coefficient morphisms reuse the native mapped-complex natural
transformations. Their identities and vertical compositions are the original
native ones. Actual coefficient functor isomorphisms therefore give mapped
spectral-sequence isomorphisms with those same page components.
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
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]

/-- The original identity coefficient transformation gives the actual native identity morphism. -/
@[simp]
theorem mapSpectralSequenceNatTrans_id (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] (E : SpectralSequence C c r₀) :
    mapSpectralSequenceNatTrans (𝟙 F) E = 𝟙 (F.mapSpectralSequence E) := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro pq
  rfl

/-- Vertical coefficient composition retains the original native morphism composition. -/
@[reassoc]
theorem mapSpectralSequenceNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H)
    (E : SpectralSequence C c r₀) :
    mapSpectralSequenceNatTrans (τ ≫ σ) E =
      mapSpectralSequenceNatTrans τ E ≫ mapSpectralSequenceNatTrans σ E := by
  apply SpectralSequence.hom_ext
  intro r hr
  change ((τ ≫ σ).mapHomologicalComplex (c r)).app (E.page r hr) =
    (τ.mapHomologicalComplex (c r)).app (E.page r hr) ≫
      (σ.mapHomologicalComplex (c r)).app (E.page r hr)
  simpa only [NatTrans.comp_app] using
    congrArg
      (fun α : F.mapHomologicalComplex (c r) ⟶ H.mapHomologicalComplex (c r) =>
        α.app (E.page r hr))
      (NatTrans.mapHomologicalComplex_comp (c r) τ σ)

/-- The identity coefficient transformation gives the identity transformation of native functors. -/
@[simp]
theorem mapSpectralSequenceFunctorNatTrans_id (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] :
    mapSpectralSequenceFunctorNatTrans (c := c) (r₀ := r₀) (𝟙 F) =
      𝟙 (F.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  intro E
  exact mapSpectralSequenceNatTrans_id F E

/-- The actual coefficient functor transformations retain vertical composition. -/
@[reassoc]
theorem mapSpectralSequenceFunctorNatTrans_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    mapSpectralSequenceFunctorNatTrans (c := c) (r₀ := r₀) (τ ≫ σ) =
      mapSpectralSequenceFunctorNatTrans τ ≫ mapSpectralSequenceFunctorNatTrans σ := by
  apply NatTrans.ext
  intro E
  exact mapSpectralSequenceNatTrans_comp τ σ E

/-- An actual coefficient functor Iso induces the native Iso with its original mapped page maps. -/
def mapSpectralSequenceIso (e : F ≅ G) (E : SpectralSequence C c r₀) :
    F.mapSpectralSequence E ≅ G.mapSpectralSequence E where
  hom := mapSpectralSequenceNatTrans e.hom E
  inv := mapSpectralSequenceNatTrans e.inv E
  hom_inv_id := by rw [← mapSpectralSequenceNatTrans_comp, e.hom_inv_id,
    mapSpectralSequenceNatTrans_id]
  inv_hom_id := by rw [← mapSpectralSequenceNatTrans_comp, e.inv_hom_id,
    mapSpectralSequenceNatTrans_id]

/-- The native coefficient Iso retains the existing mapped-complex Iso on every full page. -/
@[simp]
theorem mapSpectralSequenceIso_hom (e : F ≅ G) (E : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) :
    ((mapSpectralSequenceIso e E).hom).hom r hr =
      ((e.mapHomologicalComplex (c r)).hom).app (E.page r hr) := rfl

/-- The original inverse page comparison is retained too. -/
@[simp]
theorem mapSpectralSequenceIso_inv (e : F ≅ G) (E : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) :
    ((mapSpectralSequenceIso e E).inv).hom r hr =
      ((e.mapHomologicalComplex (c r)).inv).app (E.page r hr) := rfl

/-- Actual coefficient Isos compose through their original native morphism components. -/
theorem mapSpectralSequenceIso_trans (e : F ≅ G) (e' : G ≅ H)
    (E : SpectralSequence C c r₀) :
    mapSpectralSequenceIso (e ≪≫ e') E =
      mapSpectralSequenceIso e E ≪≫ mapSpectralSequenceIso e' E := by
  apply Iso.ext
  exact mapSpectralSequenceNatTrans_comp e.hom e'.hom E

end CategoryTheory.Functor

