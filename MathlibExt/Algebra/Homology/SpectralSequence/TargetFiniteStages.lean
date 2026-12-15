/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.TargetFunctorMorphisms
public import MathlibExt.Algebra.Homology.SpectralSequence.NativeCycleBoundaryStages
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Exact target-functor comparisons of original finite native stages

The original stage-zero object is mapped literally. At each successor stage,
the native preserved-pullback isomorphism and the canonical cycles comparison
give the next stage isomorphism. Compatibility of the native homology
projection with its canonical comparison retains the original stage projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD w

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original inverse canonical cycles comparison retains the native cycles inclusion. -/
@[reassoc]
theorem nativeMapCyclesIso_inv_iCycles {c' : ComplexShape κ}
    (K : HomologicalComplex C c') (pq : κ) :
    ((K.sc pq).mapCyclesIso F).inv ≫
        ((F.mapHomologicalComplex c').obj K).iCycles pq =
      F.map (K.iCycles pq) := by
  change ((K.sc pq).mapCyclesIso F).inv ≫ ((K.sc pq).map F).iCycles =
    F.map (K.sc pq).iCycles
  rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]

/-- The original inverse cycles comparison and forward homology comparison
retain the native cycle-class projection. -/
@[reassoc]
theorem nativeMapCyclesIso_inv_homologyπ {c' : ComplexShape κ}
    (K : HomologicalComplex C c') (pq : κ) :
    ((K.sc pq).mapCyclesIso F).inv ≫
        ((F.mapHomologicalComplex c').obj K).homologyπ pq ≫
          ((HomologicalComplex.mapHomologyFunctorIso pq F).app K).hom =
      F.map (K.homologyπ pq) := by
  change ((K.sc pq).mapCyclesIso F).inv ≫ ((K.sc pq).map F).homologyπ ≫
      ((K.sc pq).mapHomologyIso F).hom = F.map (K.sc pq).homologyπ
  rw [ShortComplex.homologyπ_comp_mapHomologyIso_hom, Iso.inv_hom_id_assoc]

/-- A target comparison of finite native stages retains both original defining maps. -/
structure NativeTargetStageComparison (E : SpectralSequence C c r₀) (pq : κ) (k : ℕ) where
  iso : F.obj (nativeStage E pq k).Z ≅ (nativeStage (F.mapSpectralSequence E) pq k).Z
  inclusion : iso.hom ≫ (nativeStage (F.mapSpectralSequence E) pq k).inclusion =
    F.map (nativeStage E pq k).inclusion
  projection : iso.hom ≫ (nativeStage (F.mapSpectralSequence E) pq k).projection =
    F.map (nativeStage E pq k).projection

/-- The finite native stage comparison is constructed recursively from the original pullbacks. -/
def nativeTargetStageComparison (E : SpectralSequence C c r₀) (pq : κ) :
    ∀ k, NativeTargetStageComparison F E pq k :=
  Nat.rec
      { iso := Iso.refl _
        inclusion := by
          change 𝟙 _ ≫ 𝟙 _ = F.map (𝟙 _)
          simp only [Category.id_comp, F.map_id]
        projection := by
          change 𝟙 _ ≫ 𝟙 _ = F.map (𝟙 _)
          simp only [Category.id_comp, F.map_id] }
    (fun k e => by
      let z : F.obj ((E.page (r₀ + (k : ℤ)) (by omega)).cycles pq) ≅
          ((F.mapSpectralSequence E).page (r₀ + (k : ℤ)) (by omega)).cycles pq :=
        (((E.page (r₀ + (k : ℤ)) (by omega)).sc pq).mapCyclesIso F).symm
      let m := pullback.map
        (F.map (nativeStage E pq k).projection)
        (F.map ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq))
        (nativeStage (F.mapSpectralSequence E) pq k).projection
        (((F.mapSpectralSequence E).page (r₀ + (k : ℤ)) (by omega)).iCycles pq)
        e.iso.hom z.hom (𝟙 _)
        (by simpa only [Category.comp_id] using e.projection.symm)
        (by simpa only [Category.comp_id] using
          (nativeMapCyclesIso_inv_iCycles F
            (E.page (r₀ + (k : ℤ)) (by omega)) pq).symm)
      let q := PreservesPullback.iso F (nativeStage E pq k).projection
        ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq) ≪≫ asIso m
      refine { iso := q, inclusion := ?_, projection := ?_ }
      · change (PreservesPullback.iso F (nativeStage E pq k).projection
            ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq)).hom ≫
          m ≫ pullback.fst _ _ ≫
            (nativeStage (F.mapSpectralSequence E) pq k).inclusion =
          F.map (pullback.fst (nativeStage E pq k).projection
            ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq) ≫
              (nativeStage E pq k).inclusion)
        dsimp only [m, pullback.map]
        rw [pullback.lift_fst_assoc, Category.assoc, e.inclusion,
          PreservesPullback.iso_hom_fst_assoc]
        exact (F.map_comp _ _).symm
      · change (PreservesPullback.iso F (nativeStage E pq k).projection
            ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq)).hom ≫
          m ≫ pullback.snd _ _ ≫
            ((F.mapSpectralSequence E).page (r₀ + (k : ℤ)) (by omega)).homologyπ pq ≫
              ((HomologicalComplex.mapHomologyFunctorIso pq F).app
                (E.page (r₀ + (k : ℤ)) (by omega))).hom ≫
                  F.map (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ))
                    pq (by omega) (by omega)).hom =
          F.map (pullback.snd (nativeStage E pq k).projection
            ((E.page (r₀ + (k : ℤ)) (by omega)).iCycles pq) ≫
              (E.page (r₀ + (k : ℤ)) (by omega)).homologyπ pq ≫
                (E.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ))
                  pq (by omega) (by omega)).hom)
        dsimp only [m, z, pullback.map, Iso.symm_hom]
        rw [pullback.lift_snd_assoc, Category.assoc,
          nativeMapCyclesIso_inv_homologyπ_assoc, PreservesPullback.iso_hom_snd_assoc]
        simp only [F.map_comp, Category.assoc])

end CategoryTheory.SpectralSequence

