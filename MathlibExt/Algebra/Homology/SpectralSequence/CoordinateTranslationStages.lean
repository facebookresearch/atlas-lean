/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslation
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeCycleBoundaryStages
import Mathlib.Tactic

/-! # Coordinate readout of the actual native cycle and boundary stages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- The actual native stage chart retains both original page readers. -/
structure CoordinateTranslateStageChart
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) where
  iso : (nativeStage (coordinateTranslate E t) p k).Z ≅ (nativeStage E (p - t) k).Z
  inclusion_comm : iso.hom ≫ (nativeStage E (p - t) k).inclusion =
    (nativeStage (coordinateTranslate E t) p k).inclusion ≫
      (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom
  projection_comm : iso.hom ≫ (nativeStage E (p - t) k).projection =
    (nativeStage (coordinateTranslate E t) p k).projection ≫
      (coordinateTranslateXIso E t p (r₀ + (k : ℤ)) (by omega)).hom

/-- Native pullback maps construct the coordinate stage chart recursively. -/
def coordinateTranslateStageChart
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) : ∀ k, CoordinateTranslateStageChart E t p k
  | 0 =>
    { iso := coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)
      inclusion_comm := by simp only [nativeStage, Category.comp_id, Category.id_comp]
      projection_comm := by simp only [nativeStage, Category.comp_id, Category.id_comp] }
  | k + 1 =>
    let s := coordinateTranslateStageChart E t p k
    let K := E.page (r₀ + (k : ℤ)) (by omega)
    let L := (coordinateTranslate E t).page (r₀ + (k : ℤ)) (by omega)
    let u := pullback.map
      (nativeStage (coordinateTranslate E t) p k).projection (L.iCycles p)
      (nativeStage E (p - t) k).projection (K.iCycles (p - t))
      s.iso.hom (coordinateTranslateCyclesIso K t p).hom
      (coordinateTranslatePageAtIso K t p).hom s.projection_comm.symm
      (coordinateTranslateCyclesIso_hom_iCycles K t p).symm
    { iso := asIso u
      inclusion_comm := by
        change u ≫ (pullback.fst _ _ ≫ (nativeStage E (p - t) k).inclusion) =
          (pullback.fst _ _ ≫ (nativeStage (coordinateTranslate E t) p k).inclusion) ≫ _
        simp only [u, pullback.map, pullback.lift_fst_assoc, Category.assoc,
          s.inclusion_comm]
      projection_comm := by
        change u ≫ (pullback.snd _ _ ≫ K.homologyπ (p - t) ≫
          (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ)) (p - t)
            (by omega) (by omega)).hom) =
          (pullback.snd _ _ ≫ L.homologyπ p ≫
            ((coordinateTranslate E t).iso (r₀ + (k : ℤ))
              (r₀ + ((k + 1 : ℕ) : ℤ)) p (by omega) (by omega)).hom) ≫ _
        simp only [u, pullback.map, pullback.lift_snd_assoc, Category.assoc,
          coordinateTranslate_iso_hom]
        rw [← coordinateTranslateHomologyIso_homologyπ_assoc]
        dsimp [coordinateTranslateXIso, coordinateTranslatePageAtIso,
          HomologicalComplex.restrictionXIso]
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id] }

@[reassoc (attr := simp)]
theorem coordinateTranslateStageChart_inclusion
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) :
    (coordinateTranslateStageChart E t p k).iso.hom ≫
        (nativeStage E (p - t) k).inclusion =
      (nativeStage (coordinateTranslate E t) p k).inclusion ≫
        (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom :=
  (coordinateTranslateStageChart E t p k).inclusion_comm

@[reassoc (attr := simp)]
theorem coordinateTranslateStageChart_projection
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) :
    (coordinateTranslateStageChart E t p k).iso.hom ≫
        (nativeStage E (p - t) k).projection =
      (nativeStage (coordinateTranslate E t) p k).projection ≫
        (coordinateTranslateXIso E t p (r₀ + (k : ℤ)) (by omega)).hom :=
  (coordinateTranslateStageChart E t p k).projection_comm

/-- The translated stage projection kernel is the original native boundary kernel. -/
def coordinateTranslateStageKernelIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) :
    kernel (nativeStage (coordinateTranslate E t) p k).projection ≅
      kernel (nativeStage E (p - t) k).projection where
  hom := kernel.lift _
    (kernel.ι _ ≫ (coordinateTranslateStageChart E t p k).iso.hom) (by
      rw [Category.assoc, coordinateTranslateStageChart_projection,
        ← Category.assoc, kernel.condition, zero_comp])
  inv := kernel.lift _
    (kernel.ι _ ≫ (coordinateTranslateStageChart E t p k).iso.inv) (by
      apply (cancel_mono
        (coordinateTranslateXIso E t p (r₀ + (k : ℤ)) (by omega)).hom).1
      rw [zero_comp, Category.assoc, ← coordinateTranslateStageChart_projection,
        Category.assoc, Iso.inv_hom_id_assoc, kernel.condition])
  hom_inv_id := by
    apply (cancel_mono (kernel.ι _)).1
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι _)).1
    simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem coordinateTranslateStageKernelIso_inclusion
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀)
    (t p : ℤ × ℤ) (k : ℕ) :
    (coordinateTranslateStageKernelIso E t p k).hom ≫
        kernel.ι (nativeStage E (p - t) k).projection ≫
          (nativeStage E (p - t) k).inclusion =
      (kernel.ι (nativeStage (coordinateTranslate E t) p k).projection ≫
        (nativeStage (coordinateTranslate E t) p k).inclusion) ≫
          (coordinateTranslateXIso E t p (r₀ + (0 : ℕ)) (by omega)).hom := by
  simp only [coordinateTranslateStageKernelIso, kernel.lift_ι_assoc,
    Category.assoc, coordinateTranslateStageChart_inclusion]

end CategoryTheory.SpectralSequence
