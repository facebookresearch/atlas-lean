/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFiniteCoefficientNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFiniteSubobjects
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeFinitePageMaps

/-!
# **Coefficient transport of finite cycles, boundaries and projections**

The cycle and boundary subobjects of the initial page carry their canonical
maps under a coefficient transformation \(\tau : F \to G\). Their comparisons
with \(F(Z_k E)\) and \(F(B_k E)\) commute with these maps and with the quotient
projection to page \(r_0+k\). The statements apply at every finite stage.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The finite cycle comparison commutes with a coefficient transformation. -/
@[reassoc]
theorem nativeTargetCyclesIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeCycles E pq k : C) ≫ (nativeTargetCyclesIso G E pq k).hom =
      (nativeTargetCyclesIso F E pq k).hom ≫
        nativeCyclesMap (Functor.mapSpectralSequenceNatTrans τ E) pq k := by
  apply (cancel_mono (nativeCycles (G.mapSpectralSequence E) pq k).arrow).1
  simp only [Category.assoc, nativeTargetCyclesIso_hom_arrow,
    nativeTargetCyclesIso_hom_arrow_assoc, nativeCyclesMap_arrow,
    Functor.mapSpectralSequenceNatTrans_hom_f]
  exact (τ.naturality (nativeCycles E pq k).arrow).symm

/-- The finite boundary comparison commutes with a coefficient transformation. -/
@[reassoc]
theorem nativeTargetBoundariesIso_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeBoundaries E pq k : C) ≫ (nativeTargetBoundariesIso G E pq k).hom =
      (nativeTargetBoundariesIso F E pq k).hom ≫
        nativeBoundariesMap (Functor.mapSpectralSequenceNatTrans τ E) pq k := by
  apply (cancel_mono (nativeBoundaries (G.mapSpectralSequence E) pq k).arrow).1
  simp only [Category.assoc, nativeTargetBoundariesIso_hom_arrow,
    nativeTargetBoundariesIso_hom_arrow_assoc, nativeBoundariesMap_arrow,
    Functor.mapSpectralSequenceNatTrans_hom_f]
  exact (τ.naturality (nativeBoundaries E pq k).arrow).symm

/-- The finite cycle comparison is natural in a spectral-sequence morphism. -/
@[reassoc]
theorem nativeTargetCyclesIso_naturality
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) (k : ℕ) :
    F.map (nativeCyclesMap φ pq k) ≫ (nativeTargetCyclesIso F E' pq k).hom =
      (nativeTargetCyclesIso F E pq k).hom ≫
        nativeCyclesMap (F.mapSpectralSequenceMap φ) pq k := by
  apply (cancel_mono (nativeCycles (F.mapSpectralSequence E') pq k).arrow).1
  simp only [Category.assoc, nativeTargetCyclesIso_hom_arrow,
    nativeTargetCyclesIso_hom_arrow_assoc, nativeCyclesMap_arrow,
    Functor.mapSpectralSequenceMap_hom_f, ← F.map_comp, nativeCyclesMap_arrow]

/-- The finite boundary comparison is natural in a spectral-sequence morphism. -/
@[reassoc]
theorem nativeTargetBoundariesIso_naturality
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) (k : ℕ) :
    F.map (nativeBoundariesMap φ pq k) ≫ (nativeTargetBoundariesIso F E' pq k).hom =
      (nativeTargetBoundariesIso F E pq k).hom ≫
        nativeBoundariesMap (F.mapSpectralSequenceMap φ) pq k := by
  apply (cancel_mono (nativeBoundaries (F.mapSpectralSequence E') pq k).arrow).1
  simp only [Category.assoc, nativeTargetBoundariesIso_hom_arrow,
    nativeTargetBoundariesIso_hom_arrow_assoc, nativeBoundariesMap_arrow,
    Functor.mapSpectralSequenceMap_hom_f, ← F.map_comp, nativeBoundariesMap_arrow]

/-- The two finite subobject comparisons retain the boundary inclusion into cycles. -/
@[reassoc]
theorem nativeTargetBoundaryInclusion
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    F.map (nativeBoundaryInclusion E pq k) ≫ (nativeTargetCyclesIso F E pq k).hom =
      (nativeTargetBoundariesIso F E pq k).hom ≫
        nativeBoundaryInclusion (F.mapSpectralSequence E) pq k := by
  apply (cancel_mono (nativeCycles (F.mapSpectralSequence E) pq k).arrow).1
  calc
    _ = F.map (nativeBoundaryInclusion E pq k) ≫ F.map (nativeCycles E pq k).arrow := by
      rw [Category.assoc, nativeTargetCyclesIso_hom_arrow]
    _ = F.map (nativeBoundaries E pq k).arrow := by
      rw [← F.map_comp, nativeBoundaryInclusion_arrow]
    _ = (nativeTargetBoundariesIso F E pq k).hom ≫
        (nativeBoundaries (F.mapSpectralSequence E) pq k).arrow :=
      (nativeTargetBoundariesIso_hom_arrow F E pq k).symm
    _ = _ := by rw [Category.assoc, nativeBoundaryInclusion_arrow]

/-- Exact coefficient transport preserves the finite quotient projection to its page. -/
@[reassoc]
theorem nativeTargetFinitePageProjection
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    F.map (nativeFinitePageProjection E pq k) =
      (nativeTargetCyclesIso F E pq k).hom ≫
        nativeFinitePageProjection (F.mapSpectralSequence E) pq k := by
  dsimp only [nativeFinitePageProjection, nativeTargetCyclesIso]
  simp only [Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [(nativeTargetStageComparison F E pq k).projection]

/-- A coefficient transformation retains both routes from original cycles to the mapped page. -/
@[reassoc]
theorem nativeTargetFinitePageProjection_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeCycles E pq k : C) ≫ G.map (nativeFinitePageProjection E pq k) =
      (nativeTargetCyclesIso F E pq k).hom ≫
        nativeCyclesMap (Functor.mapSpectralSequenceNatTrans τ E) pq k ≫
          nativeFinitePageProjection (G.mapSpectralSequence E) pq k := by
  rw [nativeTargetFinitePageProjection G E pq k]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ nativeFinitePageProjection (G.mapSpectralSequence E) pq k)
    (nativeTargetCyclesIso_coefficient τ E pq k)

/-- Successive coefficient transformations preserve the complete finite cycle square. -/
@[reassoc]
theorem nativeTargetCyclesIso_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeCycles E pq k : C) ≫ σ.app (nativeCycles E pq k : C) ≫
        (nativeTargetCyclesIso H E pq k).hom =
      (nativeTargetCyclesIso F E pq k).hom ≫
        nativeCyclesMap (Functor.mapSpectralSequenceNatTrans (τ ≫ σ) E) pq k := by
  simpa only [NatTrans.comp_app, Category.assoc] using
    nativeTargetCyclesIso_coefficient (τ ≫ σ) E pq k

/-- Successive coefficient transformations preserve the complete finite boundary square. -/
@[reassoc]
theorem nativeTargetBoundariesIso_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeBoundaries E pq k : C) ≫ σ.app (nativeBoundaries E pq k : C) ≫
        (nativeTargetBoundariesIso H E pq k).hom =
      (nativeTargetBoundariesIso F E pq k).hom ≫
        nativeBoundariesMap (Functor.mapSpectralSequenceNatTrans (τ ≫ σ) E) pq k := by
  simpa only [NatTrans.comp_app, Category.assoc] using
    nativeTargetBoundariesIso_coefficient (τ ≫ σ) E pq k

end CategoryTheory.SpectralSequence
