/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestrictStart
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartNaturality
import Mathlib.Tactic

/-! # Finite-stage readers for coordinate translation and native restart

The existing coordinate stage chart identifies the actual finite cycle representatives.
Its projection law supplies the canonical finite-page reader needed for the native
infinity restart comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- The coordinate stage chart on the actual native finite cycle representatives. -/
def coordinateTranslateNativeCyclesIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (nativeCycles (coordinateTranslate E t) p N : C) ≅
      (nativeCycles E (p - t) N : C) :=
  Subobject.underlyingIso (nativeStage (coordinateTranslate E t) p N).inclusion ≪≫
    (coordinateTranslateStageChart E t p N).iso ≪≫
      (Subobject.underlyingIso (nativeStage E (p - t) N).inclusion).symm

@[reassoc (attr := simp)]
theorem coordinateTranslateNativeCyclesIso_arrow
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (coordinateTranslateNativeCyclesIso E t p N).hom ≫ (nativeCycles E (p - t) N).arrow =
      (nativeCycles (coordinateTranslate E t) p N).arrow ≫
        (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom := by
  simp only [coordinateTranslateNativeCyclesIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Subobject.underlyingIso_arrow, coordinateTranslateStageChart_inclusion]
  rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

@[reassoc]
theorem coordinateTranslateNativeCyclesIso_projection
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (coordinateTranslateNativeCyclesIso E t p N).hom ≫
        nativeFinitePageProjection E (p - t) N =
      nativeFinitePageProjection (coordinateTranslate E t) p N ≫
        (coordinateTranslateXIso E t p (r₀ + (N : ℤ)) (by omega)).hom := by
  simp only [coordinateTranslateNativeCyclesIso, nativeFinitePageProjection,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    coordinateTranslateStageChart_projection]

/-- The genuine coordinate cycle readout retains the original inclusion into each finite stage. -/
@[reassoc]
theorem coordinateTranslateInfinityCyclesIso_toStage
    [LocallySmall.{v} C] [WellPowered.{v} C]
    [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (coordinateTranslateInfinityCyclesIso E t p).hom ≫ nativeInfinityCyclesToStage E (p - t) N =
      nativeInfinityCyclesToStage (coordinateTranslate E t) p N ≫
        (coordinateTranslateNativeCyclesIso E t p N).hom := by
  apply (cancel_mono (nativeCycles E (p - t) N).arrow).1
  simp only [Category.assoc, nativeInfinityCyclesToStage, Subobject.ofLE_arrow,
    Subobject.ofLE_arrow_assoc, coordinateTranslateNativeCyclesIso_arrow,
    coordinateTranslateInfinityCyclesIso_arrow]

/-- The arithmetic initial-page chart of native restart commutes with coordinate readout. -/
@[reassoc]
theorem coordinateTranslate_nativeRestartInitialChart
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (coordinateTranslateXIso
      (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p
      ((r₀ + (N : ℤ)) + (0 : ℕ)) (by omega)).hom ≫
        (nativeRestartPageXIso E (p - t) N 0).hom =
      (nativeRestartPageXIso (coordinateTranslate E t) p N 0).hom ≫
        (coordinateTranslateXIso E t p (r₀ + (N : ℤ)) (by omega)).hom := by
  dsimp [nativeRestartPageXIso, pageXIsoOfEq, coordinateTranslateXIso,
    coordinateTranslatePageAtIso, HomologicalComplex.restrictionXIso]
  simp only [Nat.add_zero, add_zero, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, Category.id_comp]

end CategoryTheory.SpectralSequence
