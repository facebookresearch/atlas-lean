/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetTransportComposition

/-! # Identity coherence of exact native infinity transport

The original native page identity comparison retains identity coordinates.
The exact identity transport therefore recovers the original stage, cycle,
boundary and infinity quotient maps through that actual native comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C] [HasColimitsOfShape (Discrete ℕ) C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The exact identity target comparison retains the original finite-stage map. -/
@[reassoc]
theorem nativeTargetStageComparison_id (X : SpectralSequence C c r₀)
    (pq : κ) (k : ℕ) :
    (nativeTargetStageComparison (𝟭 C) X pq k).iso.hom ≫
        (nativeStageMap (Functor.mapSpectralSequenceIdIso X).hom pq k).hom = 𝟙 _ := by
  apply (cancel_mono (nativeStage X pq k).inclusion).1
  simp only [Category.assoc, nativeStageMap_inclusion,
    Functor.mapSpectralSequenceIdIso_hom_f, Category.comp_id, Category.id_comp]
  exact (nativeTargetStageComparison (𝟭 C) X pq k).inclusion

/-- The identity target comparison retains the original finite-cycle map. -/
@[reassoc]
theorem nativeTargetCyclesIso_id (X : SpectralSequence C c r₀)
    (pq : κ) (k : ℕ) :
    (nativeTargetCyclesIso (𝟭 C) X pq k).hom ≫
        nativeCyclesMap (Functor.mapSpectralSequenceIdIso X).hom pq k = 𝟙 _ := by
  apply (cancel_mono (nativeCycles X pq k).arrow).1
  simp only [Category.assoc, nativeCyclesMap_arrow, Functor.mapSpectralSequenceIdIso_hom_f,
    Category.comp_id, Category.id_comp]
  exact nativeTargetCyclesIso_hom_arrow (𝟭 C) X pq k

/-- The identity target comparison retains the original finite kernel-boundary map. -/
@[reassoc]
theorem nativeTargetBoundariesIso_id (X : SpectralSequence C c r₀)
    (pq : κ) (k : ℕ) :
    (nativeTargetBoundariesIso (𝟭 C) X pq k).hom ≫
        nativeBoundariesMap (Functor.mapSpectralSequenceIdIso X).hom pq k = 𝟙 _ := by
  apply (cancel_mono (nativeBoundaries X pq k).arrow).1
  simp only [Category.assoc, nativeBoundariesMap_arrow, Functor.mapSpectralSequenceIdIso_hom_f,
    Category.comp_id, Category.id_comp]
  exact nativeTargetBoundariesIso_hom_arrow (𝟭 C) X pq k

/-- The genuine infinity-cycle identity target comparison recovers the original cycles. -/
@[reassoc]
theorem nativeTargetInfinityCyclesIso_id (X : SpectralSequence C c r₀) (pq : κ) :
    (nativeTargetInfinityCyclesIso (𝟭 C) X pq).hom ≫
        nativeInfinityCyclesMap (Functor.mapSpectralSequenceIdIso X).hom pq = 𝟙 _ := by
  apply (cancel_mono (nativeInfinityCycles X pq).arrow).1
  simp only [Category.assoc, nativeInfinityCyclesMap_arrow,
    Functor.mapSpectralSequenceIdIso_hom_f, Category.comp_id, Category.id_comp]
  exact nativeTargetInfinityCyclesIso_arrow (𝟭 C) X pq

/-- The original epic infinity projection gives the actual identity quotient comparison. -/
@[reassoc]
theorem nativeTargetInfinityIso_id_hom (X : SpectralSequence C c r₀) (pq : κ) :
    (nativeTargetInfinityIso (𝟭 C) X pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceIdIso X).hom pq = 𝟙 _ := by
  apply (cancel_epi (nativeInfinityPageProjection X pq)).1
  change (𝟭 C).map (nativeInfinityPageProjection X pq) ≫
      (nativeTargetInfinityIso (𝟭 C) X pq).hom ≫
        nativeInfinityMap (Functor.mapSpectralSequenceIdIso X).hom pq =
    nativeInfinityPageProjection X pq ≫ 𝟙 _
  simp only [Category.assoc, nativeTargetInfinityIso_projection_assoc,
    nativeInfinityPageProjection_map, Category.comp_id]
  rw [nativeTargetInfinityCyclesIso_id_assoc, Category.id_comp]

/-- The full identity target infinity comparison is the original infinity identity Iso. -/
theorem nativeTargetInfinityIso_id (X : SpectralSequence C c r₀) (pq : κ) :
    nativeTargetInfinityIso (𝟭 C) X pq ≪≫
        (nativeInfinityPageFunctor (C := C) (c := c) (r₀ := r₀) pq).mapIso
          (Functor.mapSpectralSequenceIdIso X) =
      Iso.refl (nativeInfinityPage X pq) := by
  apply Iso.ext
  simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom] using
    nativeTargetInfinityIso_id_hom X pq

end CategoryTheory.SpectralSequence

