/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetCoefficientCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficients

/-! # Vertical coefficient coherence of exact native infinity transport

The identity and composite coefficient transformations use the original
native mapped morphisms. Their actual infinity maps satisfy the same identity
and composition laws through the canonical target comparisons. Actual
coefficient functor Isos give the corresponding full infinity Iso square.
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
  {F G H : C ⥤ D}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology] [H.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  [PreservesLimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{0, 0} G]
  [PreservesLimitsOfSize.{0, 0} H] [PreservesColimitsOfSize.{0, 0} H]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original identity coefficient morphism has the actual native infinity identity map. -/
@[simp]
theorem nativeTargetInfinityCoefficient_id
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (X : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans (𝟙 F) X) pq = 𝟙 _ := by
  rw [Functor.mapSpectralSequenceNatTrans_id, nativeInfinityMap_id]

/-- Vertical coefficient composition preserves the actual original native infinity maps. -/
@[reassoc]
theorem nativeTargetInfinityCoefficient_comp (τ : F ⟶ G) (σ : G ⟶ H)
    (X : SpectralSequence C c r₀) (pq : κ) :
    nativeInfinityMap (Functor.mapSpectralSequenceNatTrans (τ ≫ σ) X) pq =
      nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ X) pq ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ X) pq := by
  rw [Functor.mapSpectralSequenceNatTrans_comp, nativeInfinityMap_comp]

/-- The original two coefficient components retain the complete infinity comparison square. -/
@[reassoc]
theorem nativeTargetInfinityIso_coefficient_comp (τ : F ⟶ G) (σ : G ⟶ H)
    (X : SpectralSequence C c r₀) (pq : κ) :
    τ.app (nativeInfinityPage X pq) ≫ σ.app (nativeInfinityPage X pq) ≫
        (nativeTargetInfinityIso H X pq).hom =
      (nativeTargetInfinityIso F X pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ X) pq ≫
          nativeInfinityMap (Functor.mapSpectralSequenceNatTrans σ X) pq := by
  have h := nativeTargetInfinityIso_coefficient (τ ≫ σ) X pq
  rw [nativeTargetInfinityCoefficient_comp] at h
  simpa only [NatTrans.comp_app, Category.assoc] using h

/-- An actual coefficient functor Iso gives the full canonical infinity Iso square. -/
theorem nativeTargetInfinityIso_coefficient_iso (e : F ≅ G)
    (X : SpectralSequence C c r₀) (pq : κ) :
    e.app (nativeInfinityPage X pq) ≪≫ nativeTargetInfinityIso G X pq =
      nativeTargetInfinityIso F X pq ≪≫
        (nativeInfinityPageFunctor (C := D) (c := c) (r₀ := r₀) pq).mapIso
          (Functor.mapSpectralSequenceIso e X) := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom] using
    nativeTargetInfinityIso_coefficient e.hom X pq

end CategoryTheory.SpectralSequence

