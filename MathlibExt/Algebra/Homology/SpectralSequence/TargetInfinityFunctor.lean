/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinitySubobjects
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Canonical exact target-functor transport of the genuine native infinity page

The infinity cycle and boundary comparisons retain their actual original
inclusion. The native preserved-cokernel comparison therefore gives the
infinity quotient isomorphism and its original projection characteristic.
Every native spectral-sequence morphism is natural through this comparison.
The explicit small-limit and small-colimit preservation hypotheses are
sufficient structural conditions; no arbitrary global-sections exactness
claim or expected infinity comparison is supplied.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

local instance {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (F.map f) :=
  preserves_epi_of_preservesColimit F f

/-- The original native infinity-cycle morphisms are natural through exact target transport. -/
@[reassoc]
theorem nativeTargetInfinityCyclesIso_naturality
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) :
    F.map (nativeInfinityCyclesMap φ pq) ≫
        (nativeTargetInfinityCyclesIso F E' pq).hom =
      (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityCyclesMap (F.mapSpectralSequenceMap φ) pq := by
  apply (cancel_mono (nativeInfinityCycles (F.mapSpectralSequence E') pq).arrow).1
  simp only [Category.assoc, nativeTargetInfinityCyclesIso_arrow,
    nativeTargetInfinityCyclesIso_arrow_assoc, nativeInfinityCyclesMap_arrow,
    F.mapSpectralSequenceMap_hom_f]
  rw [← F.map_comp, nativeInfinityCyclesMap_arrow, F.map_comp]

/-- The canonical infinity comparison is the actual preserved cokernel
followed by the original boundary/cycle quotient comparison. -/
def nativeTargetInfinityIso (E : SpectralSequence C c r₀) (pq : κ) :
    F.obj (nativeInfinityPage E pq) ≅
      nativeInfinityPage (F.mapSpectralSequence E) pq :=
  PreservesCokernel.iso F (nativeInfinityBoundaryInclusion E pq) ≪≫
    cokernel.mapIso (F.map (nativeInfinityBoundaryInclusion E pq))
      (nativeInfinityBoundaryInclusion (F.mapSpectralSequence E) pq)
      (nativeTargetInfinityBoundariesIso F E pq) (nativeTargetInfinityCyclesIso F E pq)
      (nativeTargetInfinityBoundarySquare F E pq)

/-- The actual infinity quotient comparison retains the mapped original quotient projection. -/
@[reassoc (attr := simp)]
theorem nativeTargetInfinityIso_projection (E : SpectralSequence C c r₀) (pq : κ) :
    F.map (nativeInfinityPageProjection E pq) ≫ (nativeTargetInfinityIso F E pq).hom =
      (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityPageProjection (F.mapSpectralSequence E) pq := by
  change F.map (cokernel.π (nativeInfinityBoundaryInclusion E pq)) ≫
      (PreservesCokernel.iso F (nativeInfinityBoundaryInclusion E pq)).hom ≫
        (cokernel.mapIso (F.map (nativeInfinityBoundaryInclusion E pq))
          (nativeInfinityBoundaryInclusion (F.mapSpectralSequence E) pq)
          (nativeTargetInfinityBoundariesIso F E pq) (nativeTargetInfinityCyclesIso F E pq)
          (nativeTargetInfinityBoundarySquare F E pq)).hom = _
  rw [PreservesCokernel.π_iso_hom_assoc]
  exact cokernel.π_desc _ _ _

/-- The inverse quotient comparison has the inverse original cycle comparison as its reader. -/
@[reassoc]
theorem nativeTargetInfinityIso_inv_projection (E : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityPageProjection (F.mapSpectralSequence E) pq ≫
        (nativeTargetInfinityIso F E pq).inv =
      (nativeTargetInfinityCyclesIso F E pq).inv ≫
        F.map (nativeInfinityPageProjection E pq) := by
  apply (cancel_mono (nativeTargetInfinityIso F E pq).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, nativeTargetInfinityIso_projection, Iso.inv_hom_id_assoc]

/-- Every actual native morphism is natural through the canonical infinity quotient comparison. -/
theorem nativeTargetInfinityIso_naturality
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) :
    F.map (nativeInfinityMap φ pq) ≫ (nativeTargetInfinityIso F E' pq).hom =
      (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (F.mapSpectralSequenceMap φ) pq := by
  apply (cancel_epi (F.map (nativeInfinityPageProjection E pq))).1
  simp only [Category.assoc, nativeTargetInfinityIso_projection_assoc,
    nativeInfinityPageProjection_map]
  rw [← Category.assoc, ← F.map_comp, nativeInfinityPageProjection_map,
    F.map_comp, Category.assoc, nativeTargetInfinityIso_projection,
    nativeTargetInfinityCyclesIso_naturality_assoc]

/-- Inverse exact-target infinity readers retain every actual mapped native morphism. -/
@[reassoc]
theorem nativeTargetInfinityIso_inv_naturality
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) :
    nativeInfinityMap (F.mapSpectralSequenceMap φ) pq ≫
        (nativeTargetInfinityIso F E' pq).inv =
      (nativeTargetInfinityIso F E pq).inv ≫ F.map (nativeInfinityMap φ pq) := by
  apply (cancel_mono (nativeTargetInfinityIso F E' pq).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, nativeTargetInfinityIso_naturality, Iso.inv_hom_id_assoc]

/-- Exact target transport is a canonical natural isomorphism
of the two actual infinity functors. -/
def nativeTargetInfinityNatIso (pq : κ) :
    nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq ⋙ F ≅
      F.mapSpectralSequenceFunctor (c := c) (r₀ := r₀) ⋙
        nativeInfinityPageFunctor (C := D) (c := c) (r₀ := r₀) pq :=
  NatIso.ofComponents (fun E => nativeTargetInfinityIso F E pq)
    (fun φ => nativeTargetInfinityIso_naturality F φ pq)

end CategoryTheory.SpectralSequence

