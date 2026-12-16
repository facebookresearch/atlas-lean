/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFiniteStages
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientCycles

/-!
# **Finite-stage transport and coefficient naturality**

For an exact coefficient functor \(F\), the canonical comparison
\(F(Z_k E) \cong Z_k(FE)\) preserves the inclusion into the initial page and
the projection to page \(r_0+k\). These two maps determine its naturality
under a spectral-sequence morphism and under a natural transformation of
coefficient functors, at every finite stage and with arbitrary integer starting page.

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

/-- The finite stage comparison is natural under an arbitrary coefficient transformation. -/
@[reassoc]
theorem nativeTargetStageComparison_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeStage E pq k).Z ≫ (nativeTargetStageComparison G E pq k).iso.hom =
      (nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStageMap (Functor.mapSpectralSequenceNatTrans τ E) pq k).hom := by
  apply (cancel_mono (nativeStage (G.mapSpectralSequence E) pq k).inclusion).1
  calc
    _ = τ.app (nativeStage E pq k).Z ≫ G.map (nativeStage E pq k).inclusion := by
      rw [Category.assoc, (nativeTargetStageComparison G E pq k).inclusion]
    _ = F.map (nativeStage E pq k).inclusion ≫
        τ.app ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
      (τ.naturality (nativeStage E pq k).inclusion).symm
    _ = ((nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStage (F.mapSpectralSequence E) pq k).inclusion) ≫
          τ.app ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) := by
      rw [(nativeTargetStageComparison F E pq k).inclusion]
    _ = _ := by
      rw [Category.assoc, nativeStageMap_inclusion]
      simp only [Functor.mapSpectralSequenceNatTrans_hom_f, Category.assoc]

/-- The finite comparison commutes with a morphism of spectral sequences. -/
@[reassoc]
theorem nativeTargetStageComparison_naturality
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) (k : ℕ) :
    F.map (nativeStageMap φ pq k).hom ≫ (nativeTargetStageComparison F E' pq k).iso.hom =
      (nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStageMap (F.mapSpectralSequenceMap φ) pq k).hom := by
  apply (cancel_mono (nativeStage (F.mapSpectralSequence E') pq k).inclusion).1
  calc
    _ = F.map (nativeStageMap φ pq k).hom ≫ F.map (nativeStage E' pq k).inclusion := by
      rw [Category.assoc, (nativeTargetStageComparison F E' pq k).inclusion]
    _ = F.map ((nativeStage E pq k).inclusion ≫
        (φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq) := by
      rw [← F.map_comp, nativeStageMap_inclusion]
    _ = ((nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStage (F.mapSpectralSequence E) pq k).inclusion) ≫
          F.map ((φ.hom (r₀ + (0 : ℕ)) (by omega)).f pq) := by
      rw [(nativeTargetStageComparison F E pq k).inclusion, F.map_comp]
    _ = _ := by
      rw [Category.assoc, nativeStageMap_inclusion]
      simp only [Functor.mapSpectralSequenceMap_hom_f, Category.assoc]

/-- The coefficient map preserves the finite projection to the actual page. -/
@[reassoc]
theorem nativeTargetStageProjection_coefficient
    (τ : F ⟶ G) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    (nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStageMap (Functor.mapSpectralSequenceNatTrans τ E) pq k).hom ≫
          (nativeStage (G.mapSpectralSequence E) pq k).projection =
      F.map (nativeStage E pq k).projection ≫
        τ.app ((E.page (r₀ + (k : ℤ)) (by omega)).X pq) := by
  rw [nativeStageMap_projection, Functor.mapSpectralSequenceNatTrans_hom_f]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ τ.app ((E.page (r₀ + (k : ℤ)) (by omega)).X pq))
    (nativeTargetStageComparison F E pq k).projection

/-- Successive coefficient components preserve the original finite-stage comparison. -/
@[reassoc]
theorem nativeTargetStageComparison_coefficient_comp
    (τ : F ⟶ G) (σ : G ⟶ H) (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) :
    τ.app (nativeStage E pq k).Z ≫ σ.app (nativeStage E pq k).Z ≫
        (nativeTargetStageComparison H E pq k).iso.hom =
      (nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStageMap (Functor.mapSpectralSequenceNatTrans τ E) pq k).hom ≫
          (nativeStageMap (Functor.mapSpectralSequenceNatTrans σ E) pq k).hom := by
  have h := nativeTargetStageComparison_coefficient (τ ≫ σ) E pq k
  rw [Functor.mapSpectralSequenceNatTrans_comp, nativeStageMap_comp] at h
  simpa only [NatTrans.comp_app, Category.assoc] using h

/-- A complex morphism and a coefficient transformation preserve the same finite-stage square. -/
@[reassoc]
theorem nativeTargetStageComparison_coefficient_interchange
    (τ : F ⟶ G) {E E' : SpectralSequence C c r₀} (φ : E ⟶ E') (pq : κ) (k : ℕ) :
    F.map (nativeStageMap φ pq k).hom ≫ τ.app (nativeStage E' pq k).Z ≫
        (nativeTargetStageComparison G E' pq k).iso.hom =
      (nativeTargetStageComparison F E pq k).iso.hom ≫
        (nativeStageMap (Functor.mapSpectralSequenceNatTrans τ E) pq k).hom ≫
          (nativeStageMap (G.mapSpectralSequenceMap φ) pq k).hom := by
  calc
    _ = τ.app (nativeStage E pq k).Z ≫ G.map (nativeStageMap φ pq k).hom ≫
        (nativeTargetStageComparison G E' pq k).iso.hom := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeTargetStageComparison G E' pq k).iso.hom)
        (τ.naturality (nativeStageMap φ pq k).hom)
    _ = τ.app (nativeStage E pq k).Z ≫
        (nativeTargetStageComparison G E pq k).iso.hom ≫
          (nativeStageMap (G.mapSpectralSequenceMap φ) pq k).hom := by
      rw [nativeTargetStageComparison_naturality G φ pq k]
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ (nativeStageMap (G.mapSpectralSequenceMap φ) pq k).hom)
        (nativeTargetStageComparison_coefficient τ E pq k)

end CategoryTheory.SpectralSequence
