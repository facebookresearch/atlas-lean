/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationRestartInfinity
public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationInfinityCoherence
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityRestartComposition
import Mathlib.Tactic

/-! # Native-Hom and repeated-coordinate coherence of the actual restart readout -/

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

/-- The complete coordinate/restart readout square preserves every original native Hom. -/
@[reassoc]
theorem coordinateTranslateRestartReadout_naturality
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (f : E ⟶ F) (t p : ℤ × ℤ) (N : ℕ) :
    nativeInfinityMap (coordinateTranslateMap f t) p ≫
        (nativeInfinityRestrictStartIso (coordinateTranslate F t) p N).hom ≫
          (coordinateTranslateInfinityIso
            (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom =
      (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        (coordinateTranslateInfinityIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom ≫
            nativeInfinityMap (restrictStartMap (r₁ := r₀ + (N : ℤ)) f (by omega)) (p - t) := by
  calc
    _ = (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        nativeInfinityMap
          (restrictStartMap (r₁ := r₀ + (N : ℤ)) (coordinateTranslateMap f t) (by omega)) p ≫
            (coordinateTranslateInfinityIso
              (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom := by
      simpa only [Category.assoc] using congrArg
        (fun a => a ≫ (coordinateTranslateInfinityIso
          (F.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom)
        (nativeInfinityRestrictStartIso_naturality (coordinateTranslateMap f t) p N)
    _ = _ := by
      simpa only [coordinateTranslateMap_restrictStartMap, Category.assoc] using congrArg
        (fun a => (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫ a)
        (coordinateTranslateInfinityIso_naturality
          (restrictStartMap (r₁ := r₀ + (N : ℤ)) f (by omega)) t p)

/-- Zero coordinate translation retains the original canonical restart unit square. -/
theorem coordinateTranslateZero_nativeInfinityRestart
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (p : ℤ × ℤ) (N : ℕ) :
    (nativeInfinityRestrictStartIso (coordinateTranslate E 0) p N).hom ≫
        nativeInfinityMap
          (coordinateTranslateZeroIso
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega))).hom p =
      nativeInfinityMap (coordinateTranslateZeroIso E).hom p ≫
        (nativeInfinityRestrictStartIso E p N).hom := by
  symm
  simpa only [coordinateTranslateZeroIso_restrictStartMap] using
    nativeInfinityRestrictStartIso_naturality (coordinateTranslateZeroIso E).hom p N

/-- Two successive coordinate readouts commute with the same original finite restart map. -/
theorem coordinateTranslateTwice_nativeInfinityRestart
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (s t p : ℤ × ℤ) (N : ℕ) :
    (nativeInfinityRestrictStartIso (coordinateTranslate (coordinateTranslate E s) t) p N).hom ≫
        (coordinateTranslateInfinityIso
          ((coordinateTranslate E s).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).hom ≫
            (coordinateTranslateInfinityIso
              (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) s (p - t)).hom =
      (coordinateTranslateInfinityIso (coordinateTranslate E s) t p).hom ≫
        (coordinateTranslateInfinityIso E s (p - t)).hom ≫
          (nativeInfinityRestrictStartIso E ((p - t) - s) N).hom := by
  calc
    _ = (coordinateTranslateInfinityIso (coordinateTranslate E s) t p).hom ≫
        (nativeInfinityRestrictStartIso (coordinateTranslate E s) (p - t) N).hom ≫
          (coordinateTranslateInfinityIso
            (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) s (p - t)).hom := by
      simpa only [Category.assoc] using congrArg
        (fun a => a ≫ (coordinateTranslateInfinityIso
          (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) s (p - t)).hom)
        (coordinateTranslate_nativeInfinityRestrictStartIso_hom (coordinateTranslate E s) t p N)
    _ = _ := by
      rw [coordinateTranslate_nativeInfinityRestrictStartIso_hom]

/-- Two successive finite restarts retain the same coordinate readout as their summed offset. -/
theorem coordinateTranslate_nativeInfinityRestart_twice
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N M : ℕ) :
    (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).hom ≫
        (nativeInfinityRestrictStartIso
          ((coordinateTranslate E t).restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) p M).hom ≫
            eqToHom (nativeRestartAddPageEq (coordinateTranslate E t) p N M) ≫
              (coordinateTranslateInfinityIso
                (E.restrictStart (r₁ := r₀ + ((N + M : ℕ) : ℤ)) (by omega)) t p).hom =
      (coordinateTranslateInfinityIso E t p).hom ≫
        (nativeInfinityRestrictStartIso E (p - t) (N + M)).hom := by
  rw [nativeInfinityRestrictStartIso_trans_hom_assoc,
    coordinateTranslate_nativeInfinityRestrictStartIso_hom]

/-- The original inverse readout has the same ordered restart/coordinate compatibility. -/
theorem coordinateTranslateRestartReadout_inverse
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (N : ℕ) :
    (nativeInfinityRestrictStartIso E (p - t) N).inv ≫
        (coordinateTranslateInfinityIso E t p).inv =
      (coordinateTranslateInfinityIso
        (E.restrictStart (r₁ := r₀ + (N : ℤ)) (by omega)) t p).inv ≫
          (nativeInfinityRestrictStartIso (coordinateTranslate E t) p N).inv :=
  (coordinateTranslate_nativeInfinityRestrictStartIso_inv E t p N).symm

end CategoryTheory.SpectralSequence
