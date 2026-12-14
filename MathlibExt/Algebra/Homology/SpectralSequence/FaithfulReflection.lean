/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Faithful reflection of full spectral-sequence morphisms

A full spectral-sequence morphism is invertible exactly when each original
page morphism is invertible. The inverse successor equation is obtained from
the equation by cancellation. A faithful homology-preserving target
functor is faithful on full morphisms and reflects their isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uK

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}
  {X Y : SpectralSequence C c r₀}

/-- Inverting all page maps of a full spectral-sequence morphism
gives its full inverse, using its successor-homology equations. -/
theorem isIso_of_isIso_hom (φ : X ⟶ Y)
    [∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr)] : IsIso φ := by
  let e : X ≅ Y :=
    { hom := φ
      inv :=
        { hom r hr := inv (φ.hom r hr)
          comm r r' pq hrr' hr := by
            apply (cancel_epi (HomologicalComplex.homologyMap (φ.hom r hr) pq)).1
            rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp,
              IsIso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp,
              ← Category.assoc, φ.comm r r' pq hrr' hr, Category.assoc,
              ← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f,
              Category.comp_id] }
      hom_inv_id := by
        apply hom_ext
        intro r hr
        exact IsIso.hom_inv_id (φ.hom r hr)
      inv_hom_id := by
        apply hom_ext
        intro r hr
        exact IsIso.inv_hom_id (φ.hom r hr) }
  change IsIso e.hom
  infer_instance

/-- The page functors detect isomorphisms of full native
spectral-sequence morphisms. -/
theorem isIso_iff_isIso_hom (φ : X ⟶ Y) :
    IsIso φ ↔ ∀ (r : ℤ) (hr : r₀ ≤ r), IsIso (φ.hom r hr) := by
  constructor
  · intro h r hr
    letI := h
    exact inferInstanceAs (IsIso ((pageFunctor C c r₀ r hr).map φ))
  · intro h
    letI := h
    exact isIso_of_isIso_hom φ

end CategoryTheory.SpectralSequence

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (T : C ⥤ D) [T.PreservesZeroMorphisms] [T.PreservesHomology]

/-- A faithful target functor is faithful on the full native
spectral-sequence morphism transport. -/
instance mapSpectralSequenceFunctor_faithful [T.Faithful] :
    (T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)).Faithful where
  map_injective {X Y} φ ψ h := by
    apply CategoryTheory.SpectralSequence.hom_ext
    intro r hr
    apply HomologicalComplex.Hom.ext
    funext pq
    apply T.map_injective
    exact congrArg (fun f => (f.hom r hr).f pq) h

/-- A target functor reflecting coefficient isomorphisms reflects
isomorphisms of full spectral-sequence morphisms. -/
instance mapSpectralSequenceFunctor_reflectsIsomorphisms [T.ReflectsIsomorphisms] :
    (T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)).ReflectsIsomorphisms where
  reflects {X Y} φ h := by
    letI : IsIso (T.mapSpectralSequenceHom φ) := h
    apply (CategoryTheory.SpectralSequence.isIso_iff_isIso_hom φ).2
    intro r hr
    let P := CategoryTheory.SpectralSequence.pageFunctor D c r₀ r hr
    letI : IsIso ((T.mapHomologicalComplex (c r)).map (φ.hom r hr)) := by
      change IsIso (P.map (T.mapSpectralSequenceHom φ))
      infer_instance
    exact isIso_of_reflects_iso (φ.hom r hr) (T.mapHomologicalComplex (c r))

/-- Faithful homology-preserving target transport detects invertibility
of the full spectral-sequence morphism. -/
theorem isIso_mapSpectralSequenceHom_iff [T.Faithful]
    {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    IsIso (T.mapSpectralSequenceHom φ) ↔ IsIso φ := by
  letI : T.ReflectsIsomorphisms := inferInstance
  constructor
  · intro h
    letI := h
    exact isIso_of_reflects_iso φ (T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀))
  · intro h
    letI := h
    exact inferInstanceAs (IsIso
      ((T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)).map φ))

/-- Equality of full morphisms is reflected by a faithful target functor,
using the page maps. -/
theorem mapSpectralSequenceHom_eq_iff [T.Faithful]
    {X Y : SpectralSequence C c r₀} (φ ψ : X ⟶ Y) :
    T.mapSpectralSequenceHom φ = T.mapSpectralSequenceHom ψ ↔ φ = ψ := by
  constructor
  · intro h
    exact (T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀)).map_injective h
  · intro h
    cases h
    rfl

end CategoryTheory.Functor
