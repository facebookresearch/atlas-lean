/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinitySubobjects
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityMaps
public import MathlibExt.CategoryTheory.Abelian.SubobjectCoordinateIso
import Mathlib.Tactic

/-! # Genuine infinity coordinate readout and arbitrary native Hom naturality -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- The translated genuine cycles and original genuine cycles are canonically isomorphic. -/
def coordinateTranslateInfinityCyclesIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    (nativeInfinityCycles (coordinateTranslate E t) p : C) ≅
      (nativeInfinityCycles E (p - t) : C) :=
  Subobject.coordinateIso
    (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega))
    (nativeInfinityCycles (coordinateTranslate E t) p) (nativeInfinityCycles E (p - t))
    (coordinateTranslateSubobjects_infinityCycles E t p)

/-- The translated genuine boundaries and original genuine boundaries are canonically isomorphic. -/
def coordinateTranslateInfinityBoundariesIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    (nativeInfinityBoundaries (coordinateTranslate E t) p : C) ≅
      (nativeInfinityBoundaries E (p - t) : C) :=
  Subobject.coordinateIso
    (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega))
    (nativeInfinityBoundaries (coordinateTranslate E t) p) (nativeInfinityBoundaries E (p - t))
    (coordinateTranslateSubobjects_infinityBoundaries E t p)

@[reassoc (attr := simp)]
theorem coordinateTranslateInfinityCyclesIso_arrow
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        (nativeInfinityCycles E (p - t)).arrow =
      (nativeInfinityCycles (coordinateTranslate E t) p).arrow ≫
        (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom := by
  exact Subobject.coordinateIso_arrow _ _ _ _

@[reassoc (attr := simp)]
theorem coordinateTranslateInfinityBoundariesIso_arrow
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    (coordinateTranslateInfinityBoundariesIso E t p).hom ≫
        (nativeInfinityBoundaries E (p - t)).arrow =
      (nativeInfinityBoundaries (coordinateTranslate E t) p).arrow ≫
        (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom := by
  exact Subobject.coordinateIso_arrow _ _ _ _

/-- The two actual coordinate charts commute with the genuine boundary inclusion. -/
theorem coordinateTranslateInfinity_boundary_square
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    nativeInfinityBoundaryInclusion (coordinateTranslate E t) p ≫
        (coordinateTranslateInfinityCyclesIso E t p).hom =
      (coordinateTranslateInfinityBoundariesIso E t p).hom ≫
        nativeInfinityBoundaryInclusion E (p - t) := by
  apply (cancel_mono (nativeInfinityCycles E (p - t)).arrow).1
  simp only [Category.assoc, coordinateTranslateInfinityCyclesIso_arrow,
    coordinateTranslateInfinityBoundariesIso_arrow, nativeInfinityBoundaryInclusion_arrow,
    nativeInfinityBoundaryInclusion_arrow_assoc]

/-- Genuine infinity of a translated sequence reads the original genuine infinity coordinate. -/
def coordinateTranslateInfinityIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    nativeInfinityPage (coordinateTranslate E t) p ≅ nativeInfinityPage E (p - t) :=
  cokernel.mapIso (nativeInfinityBoundaryInclusion (coordinateTranslate E t) p)
    (nativeInfinityBoundaryInclusion E (p - t))
    (coordinateTranslateInfinityBoundariesIso E t p)
    (coordinateTranslateInfinityCyclesIso E t p)
    (coordinateTranslateInfinity_boundary_square E t p)

@[reassoc (attr := simp)]
theorem coordinateTranslateInfinityIso_projection
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t p : ℤ × ℤ) :
    nativeInfinityPageProjection (coordinateTranslate E t) p ≫
        (coordinateTranslateInfinityIso E t p).hom =
      (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        nativeInfinityPageProjection E (p - t) := by
  exact cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
theorem coordinateTranslateInfinityCyclesIso_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) :
    nativeInfinityCyclesMap (coordinateTranslateMap f t) p ≫
        (coordinateTranslateInfinityCyclesIso F t p).hom =
      (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        nativeInfinityCyclesMap f (p - t) := by
  apply (cancel_mono (nativeInfinityCycles F (p - t)).arrow).1
  simp only [Category.assoc, coordinateTranslateInfinityCyclesIso_arrow,
    nativeInfinityCyclesMap_arrow, nativeInfinityCyclesMap_arrow_assoc,
    coordinateTranslateMap_component]

@[reassoc (attr := simp)]
theorem coordinateTranslateInfinityIso_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) :
    nativeInfinityMap (coordinateTranslateMap f t) p ≫
        (coordinateTranslateInfinityIso F t p).hom =
      (coordinateTranslateInfinityIso E t p).hom ≫ nativeInfinityMap f (p - t) := by
  apply (cancel_epi (nativeInfinityPageProjection (coordinateTranslate E t) p)).1
  calc
    nativeInfinityPageProjection (coordinateTranslate E t) p ≫
        (nativeInfinityMap (coordinateTranslateMap f t) p ≫
          (coordinateTranslateInfinityIso F t p).hom) =
        nativeInfinityCyclesMap (coordinateTranslateMap f t) p ≫
          (coordinateTranslateInfinityCyclesIso F t p).hom ≫
            nativeInfinityPageProjection F (p - t) := by
      rw [← Category.assoc, nativeInfinityPageProjection_map, Category.assoc,
        coordinateTranslateInfinityIso_projection]
    _ = (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        nativeInfinityCyclesMap f (p - t) ≫ nativeInfinityPageProjection F (p - t) := by
      rw [← Category.assoc, coordinateTranslateInfinityCyclesIso_naturality, Category.assoc]
    _ = nativeInfinityPageProjection (coordinateTranslate E t) p ≫
        ((coordinateTranslateInfinityIso E t p).hom ≫ nativeInfinityMap f (p - t)) := by
      rw [← nativeInfinityPageProjection_map, ← Category.assoc,
        ← coordinateTranslateInfinityIso_projection, Category.assoc]

/-- Genuine infinity coordinate readout is natural in arbitrary native spectral-sequence maps. -/
def coordinateTranslateInfinityNatIso (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t p : ℤ × ℤ) :
    coordinateTranslateFunctor (C := C) w r₀ t ⋙ nativeInfinityPageFunctor p ≅
      nativeInfinityPageFunctor (p - t) :=
  NatIso.ofComponents (fun E => coordinateTranslateInfinityIso E t p)
    (fun f => coordinateTranslateInfinityIso_naturality f t p)

end CategoryTheory.SpectralSequence
