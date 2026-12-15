/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestartStages
import Mathlib.Tactic

/-! # The canonical infinity square for coordinate translation and finite restart

The square uses the original native infinity restart map and the original
coordinate readout. Its equality follows from their actual finite-cycle
projection characteristics.
-/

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

/-- The original restart and coordinate readout commute on actual genuine infinity cycles. -/
@[reassoc]
theorem coordinateTranslate_nativeRestartInfinityCyclesMap
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    nativeRestartInfinityCyclesMap (coordinateTranslate E t) p N ≫
        (coordinateTranslateInfinityCyclesIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom =
      (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        nativeRestartInfinityCyclesMap E (p - t) N := by
  apply (cancel_mono
    ((nativeInfinityCycles
      (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) (p - t)).arrow ≫
        (nativeRestartPageXIso E (p - t) N 0).hom)).1
  simp only [Category.assoc, coordinateTranslateInfinityCyclesIso_arrow_assoc]
  rw [coordinateTranslate_nativeRestartInitialChart]
  rw [nativeRestartInfinityCyclesMap_finiteProjection_assoc,
    nativeRestartInfinityCyclesMap_finiteProjection]
  symm
  simpa only [Category.assoc, coordinateTranslateNativeCyclesIso_projection] using
    congrArg (fun a => a ≫ nativeFinitePageProjection E (p - t) N)
      (coordinateTranslateInfinityCyclesIso_toStage E t p N)

/-- The original native infinity restart Iso commutes with genuine coordinate readout. -/
@[reassoc]
theorem coordinateTranslate_nativeInfinityRestrictStartIso_hom
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        (coordinateTranslateInfinityIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom =
      (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeInfinityRestrictStartIso E (p - t) N).hom := by
  apply (cancel_epi (nativeInfinityPageProjection (coordinateTranslate E t) p)).1
  calc
    nativeInfinityPageProjection (coordinateTranslate E t) p ≫
        ((nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
          (coordinateTranslateInfinityIso
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom) =
        nativeRestartInfinityCyclesMap (coordinateTranslate E t) p N ≫
          (coordinateTranslateInfinityCyclesIso
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom ≫
              nativeInfinityPageProjection
                (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) (p - t) := by
      rw [← Category.assoc, nativeInfinityRestrictStartIso_projection, Category.assoc,
        coordinateTranslateInfinityIso_projection]
    _ = (coordinateTranslateInfinityCyclesIso E t p).hom ≫
        nativeRestartInfinityCyclesMap E (p - t) N ≫
          nativeInfinityPageProjection
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) (p - t) := by
      rw [← Category.assoc, coordinateTranslate_nativeRestartInfinityCyclesMap, Category.assoc]
    _ = nativeInfinityPageProjection (coordinateTranslate E t) p ≫
        ((coordinateTranslateInfinityIso E t p).hom ≫
          (nativeInfinityRestrictStartIso E (p - t) N).hom) := by
      rw [← nativeInfinityRestrictStartIso_projection, ← Category.assoc,
        ← coordinateTranslateInfinityIso_projection, Category.assoc]

/-- The two original canonical infinity Isos give the same ordered comparison. -/
theorem coordinateTranslate_nativeInfinityRestrictStartIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    nativeInfinityRestrictStartIso (coordinateTranslate E t) p N ≪≫
        coordinateTranslateInfinityIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p =
      coordinateTranslateInfinityIso E t p ≪≫ nativeInfinityRestrictStartIso E (p - t) N := by
  apply Iso.ext
  exact coordinateTranslate_nativeInfinityRestrictStartIso_hom E t p N

/-- The inverse readout has the corresponding reverse-order equality. -/
theorem coordinateTranslate_nativeInfinityRestrictStartIso_inv
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (coordinateTranslateInfinityIso
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).inv ≫
        (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).inv =
      (nativeInfinityRestrictStartIso E (p - t) N).inv ≫
        (coordinateTranslateInfinityIso E t p).inv := by
  simpa only [Iso.trans_inv] using
    congrArg Iso.inv (coordinateTranslate_nativeInfinityRestrictStartIso E t p N)

end CategoryTheory.SpectralSequence
