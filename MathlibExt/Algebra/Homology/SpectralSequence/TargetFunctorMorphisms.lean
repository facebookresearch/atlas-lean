/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.Functor

/-! # Native morphisms under the canonical target-functor construction

The existing target-functor construction retains the mapped original pages and
the canonical homology comparison. The morphisms below use those same mapped
page maps. Naturality of the existing homology comparison proves their native
successor compatibility, so the construction is an actual functor on native
spectral sequences.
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
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  {E E' E'' : SpectralSequence C c r₀}

/-- The canonical mapped native morphism retains each actual mapped original page map. -/
def mapSpectralSequenceMap (φ : E ⟶ E') :
    F.mapSpectralSequence E ⟶ F.mapSpectralSequence E' where
  hom r hr := (F.mapHomologicalComplex (c r)).map (φ.hom r hr)
  comm r r' pq hrr' hr := by
    let η := HomologicalComplex.mapHomologyFunctorIso (c := c r) pq F
    change homologyMap ((F.mapHomologicalComplex (c r)).map (φ.hom r hr)) pq ≫
        (η.hom.app (E'.page r hr) ≫ F.map (E'.iso r r' pq hrr' hr).hom) =
      (η.hom.app (E.page r hr) ≫ F.map (E.iso r r' pq hrr' hr).hom) ≫
        F.map ((φ.hom r' (by omega)).f pq)
    rw [← Category.assoc, η.hom.naturality]
    simp only [Category.assoc]
    rw [← F.map_comp, φ.comm r r' pq hrr' hr, F.map_comp]

/-- The mapped page morphism is exactly the original coefficient-functor image. -/
@[simp]
theorem mapSpectralSequenceMap_hom (φ : E ⟶ E')
    (r : ℤ) (hr : r₀ ≤ r) :
    (F.mapSpectralSequenceMap φ).hom r hr =
      (F.mapHomologicalComplex (c r)).map (φ.hom r hr) := rfl

/-- Each coordinate of the mapped native morphism is the same mapped original coordinate. -/
@[simp]
theorem mapSpectralSequenceMap_hom_f (φ : E ⟶ E')
    (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    ((F.mapSpectralSequenceMap φ).hom r hr).f pq = F.map ((φ.hom r hr).f pq) := rfl

/-- Mapping the actual native identity retains the mapped native identity. -/
@[simp]
theorem mapSpectralSequenceMap_id (E : SpectralSequence C c r₀) :
    F.mapSpectralSequenceMap (𝟙 E) = 𝟙 (F.mapSpectralSequence E) := by
  apply SpectralSequence.hom_ext
  intro r hr
  change (F.mapHomologicalComplex (c r)).map (𝟙 (E.page r hr)) =
    𝟙 ((F.mapHomologicalComplex (c r)).obj (E.page r hr))
  exact (F.mapHomologicalComplex (c r)).map_id _

/-- Mapping actual native composition retains the original mapped page compositions. -/
@[reassoc]
theorem mapSpectralSequenceMap_comp (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    F.mapSpectralSequenceMap (φ ≫ ψ) =
      F.mapSpectralSequenceMap φ ≫ F.mapSpectralSequenceMap ψ := by
  apply SpectralSequence.hom_ext
  intro r hr
  change (F.mapHomologicalComplex (c r)).map (φ.hom r hr ≫ ψ.hom r hr) =
    (F.mapHomologicalComplex (c r)).map (φ.hom r hr) ≫
      (F.mapHomologicalComplex (c r)).map (ψ.hom r hr)
  exact (F.mapHomologicalComplex (c r)).map_comp _ _

/-- The existing canonical page construction is functorial in actual native morphisms. -/
def mapSpectralSequenceFunctor :
    SpectralSequence C c r₀ ⥤ SpectralSequence D c r₀ where
  obj E := F.mapSpectralSequence E
  map φ := F.mapSpectralSequenceMap φ
  map_id E := F.mapSpectralSequenceMap_id E
  map_comp φ ψ := F.mapSpectralSequenceMap_comp φ ψ

end CategoryTheory.Functor

