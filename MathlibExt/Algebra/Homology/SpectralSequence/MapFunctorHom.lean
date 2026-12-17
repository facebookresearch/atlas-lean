/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.Functor
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# Functor transport of spectral-sequence morphisms

A homology-preserving functor maps spectral-sequence morphisms and preserves
the successor-homology equations, identities and composition. The comparison
with the spectral sequence of the mapped spectral object is natural in these
morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI uK

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}

section Morphisms

variable (T : C ⥤ D) [T.PreservesZeroMorphisms] [T.PreservesHomology]
  {X Y Z : SpectralSequence C c r₀}

/-- A homology-preserving target functor maps the full
spectral-sequence morphism, retaining its successor-homology equation. -/
def mapSpectralSequenceHom (φ : X ⟶ Y) : T.mapSpectralSequence X ⟶ T.mapSpectralSequence Y where
  hom r hr := (T.mapHomologicalComplex (c r)).map (φ.hom r hr)
  comm r r' pq hrr' hr := by
    have h := (HomologicalComplex.mapHomologyFunctorIso pq T).hom.naturality (φ.hom r hr)
    change HomologicalComplex.homologyMap
        ((T.mapHomologicalComplex (c r)).map (φ.hom r hr)) pq ≫
          (HomologicalComplex.mapHomologyFunctorIso pq T).hom.app (Y.page r hr) =
      (HomologicalComplex.mapHomologyFunctorIso pq T).hom.app (X.page r hr) ≫
        T.map (HomologicalComplex.homologyMap (φ.hom r hr) pq) at h
    simp only [mapSpectralSequence_iso, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, h, Category.assoc, ← T.map_comp,
      φ.comm r r' pq hrr' hr, T.map_comp]
    simp only [Category.assoc]

/-- Every page of target transport is the mapped page morphism. -/
@[simp]
theorem mapSpectralSequenceHom_hom (φ : X ⟶ Y) (r : ℤ) (hr : r₀ ≤ r) :
    (T.mapSpectralSequenceHom φ).hom r hr =
      (T.mapHomologicalComplex (c r)).map (φ.hom r hr) := rfl

/-- Full target transport preserves identity spectral-sequence morphisms. -/
@[simp]
theorem mapSpectralSequenceHom_id : T.mapSpectralSequenceHom (𝟙 X) = 𝟙 _ := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  change (T.mapHomologicalComplex (c r)).map (𝟙 (X.page r hr)) = 𝟙 _
  exact (T.mapHomologicalComplex (c r)).map_id _

/-- Full target transport preserves composition of the morphisms. -/
@[reassoc, simp]
theorem mapSpectralSequenceHom_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    T.mapSpectralSequenceHom (φ ≫ ψ) =
      T.mapSpectralSequenceHom φ ≫ T.mapSpectralSequenceHom ψ := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  change (T.mapHomologicalComplex (c r)).map (φ.hom r hr ≫ ψ.hom r hr) =
    (T.mapHomologicalComplex (c r)).map (φ.hom r hr) ≫
      (T.mapHomologicalComplex (c r)).map (ψ.hom r hr)
  exact (T.mapHomologicalComplex (c r)).map_comp _ _

/-- The existing object transport and the full morphism transport form
a functor between the spectral-sequence categories. -/
def mapSpectralSequenceFunctor :
    SpectralSequence C c r₀ ⥤ SpectralSequence D c r₀ where
  obj X := T.mapSpectralSequence X
  map φ := T.mapSpectralSequenceHom φ
  map_id _ := mapSpectralSequenceHom_id T
  map_comp φ ψ := mapSpectralSequenceHom_comp T φ ψ

end Morphisms

section ExactComparison

variable (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {I : Type uI} [Preorder I]
  {X Y : CategoryTheory.Abelian.SpectralObject C I}
  (data : CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore I c r₀)

local instance target_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- Exact target transport of a full spectral-object sequence map commutes
with the existing canonical whole-sequence comparison isomorphisms. -/
@[reassoc]
theorem mapSpectralObjectSpectralSequenceIso_full_naturality (φ : X ⟶ Y)
    [X.HasSpectralSequence data] [Y.HasSpectralSequence data] :
    T.mapSpectralSequenceHom (φ.spectralSequenceMap data) ≫
        (T.mapSpectralObjectSpectralSequenceIso Y data).hom =
      (T.mapSpectralObjectSpectralSequenceIso X data).hom ≫
        (T.mapSpectralObjectHom φ).spectralSequenceMap data := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  simp only [CategoryTheory.SpectralSequence.comp_hom, mapSpectralSequenceHom_hom,
    mapSpectralObjectSpectralSequenceIso_hom_hom,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_hom]
  simpa only [mapSpectralObjectSpectralSequencePageIso,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequencePageMap] using
      T.mapSpectralObjectPageIso_naturality data φ r hr

end ExactComparison

end CategoryTheory.Functor
