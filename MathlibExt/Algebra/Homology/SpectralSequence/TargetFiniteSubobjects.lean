/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFiniteStages

/-! # Original finite cycle and boundary subobjects under exact target functors

The finite cycle comparison uses the original stage isomorphism and its two
native subobject-coordinate isomorphisms. The finite boundary comparison uses
the preserved kernel of the original stage projection and that same stage
isomorphism. Both comparisons retain the original initial-page arrows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The finite cycles comparison retains the original stage coordinate choices. -/
def nativeTargetCyclesIso (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    F.obj (nativeCycles E pq k : C) ≅
      (nativeCycles (F.mapSpectralSequence E) pq k : D) :=
  F.mapIso (Subobject.underlyingIso (nativeStage E pq k).inclusion) ≪≫
    (nativeTargetStageComparison F E pq k).iso ≪≫
      (Subobject.underlyingIso (nativeStage (F.mapSpectralSequence E) pq k).inclusion).symm

/-- The finite cycle comparison has exactly the mapped original initial-page arrow. -/
@[reassoc]
theorem nativeTargetCyclesIso_hom_arrow (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeTargetCyclesIso F E pq k).hom ≫
        (nativeCycles (F.mapSpectralSequence E) pq k).arrow =
      F.map (nativeCycles E pq k).arrow := by
  change F.map (Subobject.underlyingIso (nativeStage E pq k).inclusion).hom ≫
      (nativeTargetStageComparison F E pq k).iso.hom ≫
        (Subobject.underlyingIso
          (nativeStage (F.mapSpectralSequence E) pq k).inclusion).inv ≫
            (Subobject.mk (nativeStage (F.mapSpectralSequence E) pq k).inclusion).arrow =
    F.map (Subobject.mk (nativeStage E pq k).inclusion).arrow
  rw [Subobject.underlyingIso_arrow,
    (nativeTargetStageComparison F E pq k).inclusion, ← F.map_comp,
    Subobject.underlyingIso_hom_comp_eq_mk]

/-- The finite boundary comparison uses the original kernel of the stage projection. -/
def nativeTargetBoundariesIso (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    F.obj (nativeBoundaries E pq k : C) ≅
      (nativeBoundaries (F.mapSpectralSequence E) pq k : D) := by
  let e := nativeTargetStageComparison F E pq k
  let q := kernel.mapIso
    (F.map (nativeStage E pq k).projection)
    (nativeStage (F.mapSpectralSequence E) pq k).projection
    e.iso (Iso.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id] using e.projection.symm)
  exact F.mapIso (Subobject.underlyingIso
    (kernel.ι (nativeStage E pq k).projection ≫ (nativeStage E pq k).inclusion)) ≪≫
      PreservesKernel.iso F (nativeStage E pq k).projection ≪≫ q ≪≫
        (Subobject.underlyingIso
          (kernel.ι (nativeStage (F.mapSpectralSequence E) pq k).projection ≫
            (nativeStage (F.mapSpectralSequence E) pq k).inclusion)).symm

/-- The finite boundary comparison retains the mapped original boundary-subobject arrow. -/
@[reassoc]
theorem nativeTargetBoundariesIso_hom_arrow
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeTargetBoundariesIso F E pq k).hom ≫
        (nativeBoundaries (F.mapSpectralSequence E) pq k).arrow =
      F.map (nativeBoundaries E pq k).arrow := by
  simp only [nativeTargetBoundariesIso, nativeBoundaries, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, kernel.mapIso_hom, Category.assoc,
    Subobject.underlyingIso_arrow, kernel.map, kernel.lift_ι_assoc,
    PreservesKernel.iso_hom, kernelComparison_comp_ι_assoc,
    (nativeTargetStageComparison F E pq k).inclusion, ← F.map_comp,
    Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

end CategoryTheory.SpectralSequence

