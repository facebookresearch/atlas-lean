/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetSequenceComposition
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficients
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityMaps

/-!
# **Interchange for composed coefficient functors**

Horizontal composition of coefficient transformations commutes with the
canonical comparison between successive and composite coefficient functors.
The induced infinity maps retain this square using the infinity constructions
in their target category. The canonical comparison isomorphisms additionally
use preservation of the countable cycle and boundary diagrams.

Source: derived here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : Type uE} [Category.{vE} A] [Abelian A]
  {F G : C ⥤ D} {H J : D ⥤ A}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [H.PreservesZeroMorphisms] [J.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology] [J.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- Left whiskering retains the original comparison between successive target functors. -/
@[reassoc]
theorem mapSpectralSequenceNatTrans_whiskerLeft
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (σ : H ⟶ J) (X : SpectralSequence C c r₀) :
    mapSpectralSequenceNatTrans σ (F.mapSpectralSequence X) ≫
        (mapSpectralSequenceCompIso F J X).hom =
      (mapSpectralSequenceCompIso F H X).hom ≫
        mapSpectralSequenceNatTrans (Functor.whiskerLeft F σ) X := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro pq
  change σ.app (F.obj ((X.page r hr).X pq)) ≫ 𝟙 _ =
    𝟙 _ ≫ σ.app (F.obj ((X.page r hr).X pq))
  simp only [Category.comp_id, Category.id_comp]

/-- Right whiskering retains the original comparison between successive target functors. -/
@[reassoc]
theorem mapSpectralSequenceNatTrans_whiskerRight
    (τ : F ⟶ G) (H : D ⥤ A) [H.PreservesZeroMorphisms] [H.PreservesHomology]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (X : SpectralSequence C c r₀) :
    H.mapSpectralSequenceMap (mapSpectralSequenceNatTrans τ X) ≫
        (mapSpectralSequenceCompIso G H X).hom =
      (mapSpectralSequenceCompIso F H X).hom ≫
        mapSpectralSequenceNatTrans (Functor.whiskerRight τ H) X := by
  apply SpectralSequence.hom_ext
  intro r hr
  apply HomologicalComplex.hom_ext
  intro pq
  change H.map (τ.app ((X.page r hr).X pq)) ≫ 𝟙 _ =
    𝟙 _ ≫ H.map (τ.app ((X.page r hr).X pq))
  simp only [Category.comp_id, Category.id_comp]

/-- Horizontal coefficient composition commutes with the actual composite-functor comparison. -/
@[reassoc]
theorem mapSpectralSequenceNatTrans_horizontal
    (τ : F ⟶ G) (σ : H ⟶ J) (X : SpectralSequence C c r₀) :
    H.mapSpectralSequenceMap (mapSpectralSequenceNatTrans τ X) ≫
        mapSpectralSequenceNatTrans σ (G.mapSpectralSequence X) ≫
          (mapSpectralSequenceCompIso G J X).hom =
      (mapSpectralSequenceCompIso F H X).hom ≫
        mapSpectralSequenceNatTrans
          (Functor.whiskerRight τ H ≫ Functor.whiskerLeft G σ) X := by
  rw [mapSpectralSequenceNatTrans_whiskerLeft G σ X, ← Category.assoc,
    mapSpectralSequenceNatTrans_whiskerRight τ H X, Category.assoc,
    ← mapSpectralSequenceNatTrans_comp]

variable [LocallySmall.{vE} A] [WellPowered.{vE} A] [HasWidePullbacks.{vE} A]
  [HasCoproducts.{vE} A] [HasColimitsOfShape (Discrete ℕ) A]

/-- Horizontal coefficient composition retains the induced infinity-map square. -/
@[reassoc]
theorem nativeInfinityCoefficient_horizontal
    (τ : F ⟶ G) (σ : H ⟶ J) (X : SpectralSequence C c r₀) (pq : κ) :
    SpectralSequence.nativeInfinityMap
        (H.mapSpectralSequenceMap (mapSpectralSequenceNatTrans τ X)) pq ≫
      SpectralSequence.nativeInfinityMap
        (mapSpectralSequenceNatTrans σ (G.mapSpectralSequence X)) pq ≫
      SpectralSequence.nativeInfinityMap (mapSpectralSequenceCompIso G J X).hom pq =
    SpectralSequence.nativeInfinityMap (mapSpectralSequenceCompIso F H X).hom pq ≫
      SpectralSequence.nativeInfinityMap
        (mapSpectralSequenceNatTrans
          (Functor.whiskerRight τ H ≫ Functor.whiskerLeft G σ) X) pq := by
  simpa only [SpectralSequence.nativeInfinityMap_comp, Category.assoc] using
    congrArg (fun φ => SpectralSequence.nativeInfinityMap φ pq)
      (mapSpectralSequenceNatTrans_horizontal τ σ X)

end CategoryTheory.Functor

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A spectral-sequence morphism and a coefficient transformation commute at infinity. -/
@[reassoc]
theorem nativeInfinityCoefficient_interchange
    (τ : F ⟶ G) {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) (pq : κ) :
    nativeInfinityMap (F.mapSpectralSequenceMap φ) pq ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ Y) pq =
      nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ X) pq ≫
        nativeInfinityMap (G.mapSpectralSequenceMap φ) pq := by
  simpa only [nativeInfinityMap_comp] using congrArg (fun ψ => nativeInfinityMap ψ pq)
    (Functor.mapSpectralSequenceNatTrans_naturality τ φ)

/-- Two complex morphisms and two coefficient components retain both composite routes. -/
@[reassoc]
theorem nativeInfinityCoefficient_composite_interchange
    (τ : F ⟶ G) (σ : G ⟶ H) {X Y Z : SpectralSequence C c r₀}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (pq : κ) :
    nativeInfinityMap (F.mapSpectralSequenceMap (φ ≫ ψ)) pq ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans (τ ≫ σ) Z) pq =
      nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ X) pq ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ X) pq ≫
          nativeInfinityMap (H.mapSpectralSequenceMap φ) pq ≫
            nativeInfinityMap (H.mapSpectralSequenceMap ψ) pq := by
  rw [nativeInfinityCoefficient_interchange (τ ≫ σ) (φ ≫ ψ) pq,
    Functor.mapSpectralSequenceNatTrans_comp, Functor.mapSpectralSequenceMap_comp,
    nativeInfinityMap_comp, nativeInfinityMap_comp]
  simp only [Category.assoc]

section Comparison

variable [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  [PreservesLimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{0, 0} G]

/-- The infinity-boundary comparisons commute with an arbitrary coefficient transformation. -/
@[reassoc]
theorem nativeTargetInfinityBoundariesIso_coefficient
    (τ : F ⟶ G) (X : SpectralSequence C c r₀) (pq : κ) :
    τ.app (nativeInfinityBoundaries X pq : C) ≫
        (nativeTargetInfinityBoundariesIso G X pq).hom =
      (nativeTargetInfinityBoundariesIso F X pq).hom ≫
        nativeInfinityBoundariesMap (Functor.mapSpectralSequenceNatTrans τ X) pq := by
  apply (cancel_mono (nativeInfinityBoundaries (G.mapSpectralSequence X) pq).arrow).1
  simp only [Category.assoc, nativeTargetInfinityBoundariesIso_arrow,
    nativeTargetInfinityBoundariesIso_arrow_assoc, nativeInfinityBoundariesMap_arrow,
    Functor.mapSpectralSequenceNatTrans_hom_f]
  exact (τ.naturality (nativeInfinityBoundaries X pq).arrow).symm

/-- The inverse infinity comparisons retain the coefficient transformation square. -/
@[reassoc]
theorem nativeTargetInfinityIso_inv_coefficient
    (τ : F ⟶ G) (X : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ X) pq ≫
        (nativeTargetInfinityIso G X pq).inv =
      (nativeTargetInfinityIso F X pq).inv ≫ τ.app (nativeInfinityPage X pq) := by
  have h := congrArg
    (fun f => (nativeTargetInfinityIso F X pq).inv ≫ f ≫
      (nativeTargetInfinityIso G X pq).inv)
    (nativeTargetInfinityIso_coefficient τ X pq)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    using h.symm

/-- An arbitrary readout morphism retains the original infinity coefficient square. -/
@[reassoc]
theorem nativeTargetInfinityIso_coefficient_readout
    (τ : F ⟶ G) (X : SpectralSequence C c r₀) (pq : κ) {A : C}
    (v : nativeInfinityPage X pq ⟶ A) :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ X) pq ≫
        (nativeTargetInfinityIso G X pq).inv ≫ G.map v =
      (nativeTargetInfinityIso F X pq).inv ≫ F.map v ≫ τ.app A := by
  rw [nativeTargetInfinityIso_inv_coefficient_assoc, ← τ.naturality v]

end Comparison

end CategoryTheory.SpectralSequence
