/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetSequenceComposition
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetInfinityCoefficients

/-! # Composition coherence of exact native infinity transport

The native sequence identity and composition comparisons retain identity
page coordinates. Cancellation against the original stage and subobject
arrows therefore gives the finite-stage, cycle and kernel-boundary equations.
The original epic infinity quotient projection then gives the actual
identity and two-functor composition equations on the infinity isomorphisms.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uE vE w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C] [HasColimitsOfShape (Discrete ℕ) C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasColimitsOfShape (Discrete ℕ) D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  [LocallySmall.{vE} E] [WellPowered.{vE} E] [HasWidePullbacks.{vE} E]
  [HasCoproducts.{vE} E] [HasColimitsOfShape (Discrete ℕ) E]
  (F : C ⥤ D) (G : D ⥤ E)
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesHomology] [G.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesLimitsOfSize.{0, 0} F] [PreservesColimitsOfSize.{0, 0} F]
  [PreservesLimitsOfSize.{0, 0} G] [PreservesColimitsOfSize.{0, 0} G]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

local instance {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (F.map f) :=
  preserves_epi_of_preservesColimit F f

local instance {X Y : D} (f : X ⟶ Y) [Epi f] : Epi (G.map f) :=
  preserves_epi_of_preservesColimit G f

/-- The two exact stage comparisons compose through the original native sequence comparison. -/
@[reassoc]
theorem nativeTargetStageComparison_comp (X : SpectralSequence C c r₀)
    (pq : κ) (k : ℕ) :
    G.map (nativeTargetStageComparison F X pq k).iso.hom ≫
        (nativeTargetStageComparison G (F.mapSpectralSequence X) pq k).iso.hom ≫
          (nativeStageMap (Functor.mapSpectralSequenceCompIso F G X).hom pq k).hom =
      (nativeTargetStageComparison (F ⋙ G) X pq k).iso.hom := by
  apply (cancel_mono (nativeStage ((F ⋙ G).mapSpectralSequence X) pq k).inclusion).1
  simp only [Category.assoc, nativeStageMap_inclusion,
    Functor.mapSpectralSequenceCompIso_hom_f, Category.comp_id]
  rw [(nativeTargetStageComparison G (F.mapSpectralSequence X) pq k).inclusion,
    ← G.map_comp, (nativeTargetStageComparison F X pq k).inclusion,
    (nativeTargetStageComparison (F ⋙ G) X pq k).inclusion]

/-- The original finite-cycle comparison has the same two-functor composition equation. -/
@[reassoc]
theorem nativeTargetCyclesIso_comp (X : SpectralSequence C c r₀)
    (pq : κ) (k : ℕ) :
    G.map (nativeTargetCyclesIso F X pq k).hom ≫
        (nativeTargetCyclesIso G (F.mapSpectralSequence X) pq k).hom ≫
          nativeCyclesMap (Functor.mapSpectralSequenceCompIso F G X).hom pq k =
      (nativeTargetCyclesIso (F ⋙ G) X pq k).hom := by
  apply (cancel_mono (nativeCycles ((F ⋙ G).mapSpectralSequence X) pq k).arrow).1
  simp only [Category.assoc, nativeCyclesMap_arrow,
    Functor.mapSpectralSequenceCompIso_hom_f, Category.comp_id]
  rw [nativeTargetCyclesIso_hom_arrow, ← G.map_comp,
    nativeTargetCyclesIso_hom_arrow, nativeTargetCyclesIso_hom_arrow]

/-- The original finite kernel-boundary comparison composes through the same native maps. -/
@[reassoc]
theorem nativeTargetBoundariesIso_comp (X : SpectralSequence C c r₀)
    (pq : κ) (k : ℕ) :
    G.map (nativeTargetBoundariesIso F X pq k).hom ≫
        (nativeTargetBoundariesIso G (F.mapSpectralSequence X) pq k).hom ≫
          nativeBoundariesMap (Functor.mapSpectralSequenceCompIso F G X).hom pq k =
      (nativeTargetBoundariesIso (F ⋙ G) X pq k).hom := by
  apply (cancel_mono (nativeBoundaries ((F ⋙ G).mapSpectralSequence X) pq k).arrow).1
  simp only [Category.assoc, nativeBoundariesMap_arrow,
    Functor.mapSpectralSequenceCompIso_hom_f, Category.comp_id]
  rw [nativeTargetBoundariesIso_hom_arrow, ← G.map_comp,
    nativeTargetBoundariesIso_hom_arrow, nativeTargetBoundariesIso_hom_arrow]

/-- The genuine infinity-cycle transport composes through the actual native sequence comparison. -/
@[reassoc]
theorem nativeTargetInfinityCyclesIso_comp (X : SpectralSequence C c r₀) (pq : κ) :
    G.map (nativeTargetInfinityCyclesIso F X pq).hom ≫
        (nativeTargetInfinityCyclesIso G (F.mapSpectralSequence X) pq).hom ≫
          nativeInfinityCyclesMap (Functor.mapSpectralSequenceCompIso F G X).hom pq =
      (nativeTargetInfinityCyclesIso (F ⋙ G) X pq).hom := by
  apply (cancel_mono (nativeInfinityCycles ((F ⋙ G).mapSpectralSequence X) pq).arrow).1
  simp only [Category.assoc, nativeInfinityCyclesMap_arrow,
    Functor.mapSpectralSequenceCompIso_hom_f, Category.comp_id]
  rw [nativeTargetInfinityCyclesIso_arrow, ← G.map_comp,
    nativeTargetInfinityCyclesIso_arrow, nativeTargetInfinityCyclesIso_arrow]

/-- The genuine infinity-boundary transport keeps the original mapped boundary maps. -/
@[reassoc]
theorem nativeTargetInfinityBoundariesIso_comp (X : SpectralSequence C c r₀) (pq : κ) :
    G.map (nativeTargetInfinityBoundariesIso F X pq).hom ≫
        (nativeTargetInfinityBoundariesIso G (F.mapSpectralSequence X) pq).hom ≫
          nativeInfinityBoundariesMap (Functor.mapSpectralSequenceCompIso F G X).hom pq =
      (nativeTargetInfinityBoundariesIso (F ⋙ G) X pq).hom := by
  apply (cancel_mono (nativeInfinityBoundaries ((F ⋙ G).mapSpectralSequence X) pq).arrow).1
  simp only [Category.assoc, nativeInfinityBoundariesMap_arrow,
    Functor.mapSpectralSequenceCompIso_hom_f, Category.comp_id]
  rw [nativeTargetInfinityBoundariesIso_arrow, ← G.map_comp,
    nativeTargetInfinityBoundariesIso_arrow, nativeTargetInfinityBoundariesIso_arrow]

/-- The original infinity quotient projection gives the actual two-functor composition law. -/
@[reassoc]
theorem nativeTargetInfinityIso_comp_hom (X : SpectralSequence C c r₀) (pq : κ) :
    G.map (nativeTargetInfinityIso F X pq).hom ≫
        (nativeTargetInfinityIso G (F.mapSpectralSequence X) pq).hom ≫
          nativeInfinityMap (Functor.mapSpectralSequenceCompIso F G X).hom pq =
      (nativeTargetInfinityIso (F ⋙ G) X pq).hom := by
  apply (cancel_epi (G.map (F.map (nativeInfinityPageProjection X pq)))).1
  simp only [Category.assoc, nativeTargetInfinityIso_projection_assoc,
    nativeTargetInfinityIso_projection, nativeInfinityPageProjection_map]
  rw [← Category.assoc, ← G.map_comp, nativeTargetInfinityIso_projection,
    G.map_comp, Category.assoc, nativeTargetInfinityIso_projection_assoc,
    nativeInfinityPageProjection_map, nativeTargetInfinityCyclesIso_comp_assoc]

/-- The full actual infinity isomorphisms compose through the native sequence composition Iso. -/
theorem nativeTargetInfinityIso_comp (X : SpectralSequence C c r₀) (pq : κ) :
    G.mapIso (nativeTargetInfinityIso F X pq) ≪≫
        nativeTargetInfinityIso G (F.mapSpectralSequence X) pq ≪≫
          (nativeInfinityPageFunctor (C := E) (c := c) (r₀ := r₀) pq).mapIso
            (Functor.mapSpectralSequenceCompIso F G X) =
      nativeTargetInfinityIso (F ⋙ G) X pq := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom] using
    nativeTargetInfinityIso_comp_hom F G X pq

end CategoryTheory.SpectralSequence

