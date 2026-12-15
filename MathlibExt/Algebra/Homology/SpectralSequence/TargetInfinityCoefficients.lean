/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityFunctor
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFunctorCoefficients
public import Mathlib.CategoryTheory.Whiskering

/-! # Coefficient naturality of exact native infinity transport

The coefficient transformation need not be invertible. Its original component
at the source infinity object agrees with its actual mapped native infinity
morphism through the two canonical target comparisons. The same square holds
for the actual natural isomorphisms of infinity functors.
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
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  [PreservesLimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{0, 0} G]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

local instance {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (F.map f) :=
  preserves_epi_of_preservesColimit F f

/-- Original infinity-cycle coefficient components retain the actual mapped native cycle maps. -/
@[reassoc]
theorem nativeTargetInfinityCyclesIso_coefficient (τ : F ⟶ G)
    (E : SpectralSequence C c r₀) (pq : κ) :
    τ.app (nativeInfinityCycles E pq : C) ≫
        (nativeTargetInfinityCyclesIso G E pq).hom =
      (nativeTargetInfinityCyclesIso F E pq).hom ≫
        nativeInfinityCyclesMap (Functor.mapSpectralSequenceNatTrans τ E) pq := by
  apply (cancel_mono (nativeInfinityCycles (G.mapSpectralSequence E) pq).arrow).1
  simp only [Category.assoc, nativeTargetInfinityCyclesIso_arrow,
    nativeTargetInfinityCyclesIso_arrow_assoc, nativeInfinityCyclesMap_arrow,
    Functor.mapSpectralSequenceNatTrans_hom_f]
  exact (τ.naturality (nativeInfinityCycles E pq).arrow).symm

/-- The original coefficient component on the infinity quotient is the actual mapped native
infinity morphism through the canonical target comparisons. -/
theorem nativeTargetInfinityIso_coefficient (τ : F ⟶ G)
    (E : SpectralSequence C c r₀) (pq : κ) :
    τ.app (nativeInfinityPage E pq) ≫ (nativeTargetInfinityIso G E pq).hom =
      (nativeTargetInfinityIso F E pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq := by
  apply (cancel_epi (F.map (nativeInfinityPageProjection E pq))).1
  simp only [Category.assoc, nativeTargetInfinityIso_projection_assoc,
    nativeInfinityPageProjection_map]
  rw [← Category.assoc, τ.naturality (nativeInfinityPageProjection E pq), Category.assoc,
    nativeTargetInfinityIso_projection, nativeTargetInfinityCyclesIso_coefficient_assoc]

/-- The canonical exact-target infinity natural isomorphisms preserve arbitrary
coefficient natural transformations through the actual native functors. -/
theorem nativeTargetInfinityNatIso_coefficient (τ : F ⟶ G) (pq : κ) :
    Functor.whiskerLeft (nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq) τ ≫
        (nativeTargetInfinityNatIso G pq).hom =
      (nativeTargetInfinityNatIso F pq).hom ≫
        Functor.whiskerRight (Functor.mapSpectralSequenceFunctorNatTrans τ)
          (nativeInfinityPageFunctor (C := D) (c := c) (r₀ := r₀) pq) := by
  ext E
  change τ.app (nativeInfinityPage E pq) ≫ (nativeTargetInfinityIso G E pq).hom =
    (nativeTargetInfinityIso F E pq).hom ≫
      nativeInfinityMap (Functor.mapSpectralSequenceNatTrans τ E) pq
  exact nativeTargetInfinityIso_coefficient τ E pq

end CategoryTheory.SpectralSequence

