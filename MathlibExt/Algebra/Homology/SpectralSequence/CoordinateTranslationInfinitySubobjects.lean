/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationStages
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityPage
import Mathlib.Tactic

/-! # The genuine infinity subobjects under coordinate translation

The initial-page component chart is an isomorphism. Its subobject order isomorphism
therefore transports all actual cycle intersections and boundary unions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- The native initial component gives the actual coordinate subobject order isomorphism. -/
def coordinateTranslateSubobjects
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    Subobject (((coordinateTranslate E t).page (r₀ + (0 : ℕ)) (by omega)).X p) ≃o
      Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X (p - t)) :=
  Subobject.mapIsoToOrderIso
    (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega))

/-- Every translated finite cycle is the original native finite cycle in the component chart. -/
theorem coordinateTranslateSubobjects_cycles
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) :
    coordinateTranslateSubobjects E t p (nativeCycles (coordinateTranslate E t) p k) =
      nativeCycles E (p - t) k := by
  change (Subobject.map
    (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom).obj
      (Subobject.mk (nativeStage (coordinateTranslate E t) p k).inclusion) =
        Subobject.mk (nativeStage E (p - t) k).inclusion
  rw [Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (coordinateTranslateStageChart E t p k).iso
    (coordinateTranslateStageChart_inclusion E t p k)

/-- Every translated finite boundary is the original projection kernel in the component chart. -/
theorem coordinateTranslateSubobjects_boundaries
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) :
    coordinateTranslateSubobjects E t p (nativeBoundaries (coordinateTranslate E t) p k) =
      nativeBoundaries E (p - t) k := by
  change (Subobject.map
    (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom).obj
      (Subobject.mk (kernel.ι (nativeStage (coordinateTranslate E t) p k).projection ≫
        (nativeStage (coordinateTranslate E t) p k).inclusion)) =
      Subobject.mk (kernel.ι (nativeStage E (p - t) k).projection ≫
        (nativeStage E (p - t) k).inclusion)
  rw [Subobject.map_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (coordinateTranslateStageKernelIso E t p k)
    (coordinateTranslateStageKernelIso_inclusion E t p k)

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The genuine cycle intersection is transported by an actual order isomorphism. -/
theorem coordinateTranslateSubobjects_infinityCycles
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    coordinateTranslateSubobjects E t p (nativeInfinityCycles (coordinateTranslate E t) p) =
      nativeInfinityCycles E (p - t) := by
  change coordinateTranslateSubobjects E t p (⨅ k, nativeCycles (coordinateTranslate E t) p k) =
    ⨅ k, nativeCycles E (p - t) k
  rw [map_iInf]
  simp only [coordinateTranslateSubobjects_cycles]

/-- The genuine boundary union is transported by the same component order isomorphism. -/
theorem coordinateTranslateSubobjects_infinityBoundaries
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    coordinateTranslateSubobjects E t p
        (nativeInfinityBoundaries (coordinateTranslate E t) p) =
      nativeInfinityBoundaries E (p - t) := by
  change coordinateTranslateSubobjects E t p
    (⨆ k, nativeBoundaries (coordinateTranslate E t) p k) =
      ⨆ k, nativeBoundaries E (p - t) k
  rw [map_iSup]
  simp only [coordinateTranslateSubobjects_boundaries]

end CategoryTheory.SpectralSequence
