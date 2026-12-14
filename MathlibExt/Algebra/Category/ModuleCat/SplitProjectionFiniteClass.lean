/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.SplitProjectionTotalClass
public import MathlibExt.Algebra.Homology.PartialTotalFiniteImageNaturality
private import Mathlib.Tactic

/-!
# An original graded class and its actual finite spectral-page map

The actual total cycle is lifted into partial total zero using its native
degree-zero isomorphism. Its native homology class, image epimorphism and
original zero-graded image coordinate construct the graded class. The reader
is induced by the actual total projection, and reads identity on this class.

The actual bicomplex map preserves the raw partial-total cycle and its image
and cokernel class. The original finite stable-page comparison then supplies
the native finite-page class and its coefficient naturality, with no assumed
graded or finite-page outcome.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u v

namespace ModuleCat.SplitProjection

variable {R : Type u} [Ring R] (A B : ModuleCat.{v} R)

/-- The original cycle in the actual degree-zero partial total. -/
def stageZeroVector : B ⟶ ((grid A B).partialTotal 0).X 0 := by
  letI := (grid A B).partialTotalι_f_isIso_of_le 0 0 le_rfl
  exact totalZeroVector A B ≫ inv (((grid A B).partialTotalι 0).f 0)

@[reassoc]
theorem stageZeroVector_toTotal : stageZeroVector A B ≫
    ((grid A B).partialTotalι 0).f 0 = totalZeroVector A B := by
  letI := (grid A B).partialTotalι_f_isIso_of_le 0 0 le_rfl
  simp only [stageZeroVector, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The native class of that raw partial-total cycle. -/
def stageZeroClass : B ⟶ ((grid A B).partialTotal 0).homology 0 :=
  zeroDegreeClass _ (stageZeroVector A B)

@[reassoc]
theorem stageZeroClass_toTotal : stageZeroClass A B ≫
    HomologicalComplex.homologyMap ((grid A B).partialTotalι 0) 0 = totalZeroClass A B := by
  simpa only [stageZeroClass, totalZeroClass, Category.id_comp] using
    zeroDegreeClass_naturality ((grid A B).partialTotalι 0)
      (stageZeroVector A B) (totalZeroVector A B) (𝟙 B)
        (by simpa only [Category.id_comp] using stageZeroVector_toTotal A B)

variable {A B} {A' B' : ModuleCat.{v} R}

@[reassoc]
theorem stageZeroVector_naturality (f : A ⟶ A') (g : B ⟶ B') :
    stageZeroVector A B ≫ ((grid A B).partialTotalHom (gridMap f g) 0).f 0 =
      g ≫ stageZeroVector A' B' := by
  letI := (grid A' B').partialTotalι_f_isIso_of_le 0 0 le_rfl
  have h := congrArg (fun φ ↦ φ.f 0)
    ((grid A B).partialTotalHom_ι_naturality (gridMap f g) 0)
  simp only [HomologicalComplex.comp_f] at h
  apply (cancel_mono (((grid A' B').partialTotalι 0).f 0)).1
  calc
    _ = totalZeroVector A B ≫ (total.map (gridMap f g) (ComplexShape.down ℕ)).f 0 := by
      rw [Category.assoc, h, stageZeroVector_toTotal_assoc]
    _ = g ≫ totalZeroVector A' B' := totalZeroVector_naturality f g
    _ = _ := by
      simpa only [Category.assoc] using (g ≫= stageZeroVector_toTotal A' B').symm

@[reassoc]
theorem stageZeroClass_naturality (f : A ⟶ A') (g : B ⟶ B') :
    stageZeroClass A B ≫
        HomologicalComplex.homologyMap ((grid A B).partialTotalHom (gridMap f g) 0) 0 =
      g ≫ stageZeroClass A' B' :=
  zeroDegreeClass_naturality _ _ _ _ (stageZeroVector_naturality f g)

variable (A B)

/-- The original image/cokernel class, constructed before a finite-page comparison. -/
def gradedZeroClass : B ⟶ (grid A B).partialTotalHomologyGradedPiece 0 0 :=
  stageZeroClass A B ≫
    factorThruImage (HomologicalComplex.homologyMap ((grid A B).partialTotalι 0) 0) ≫
      ((grid A B).partialTotalHomologyGradedPieceZeroIsoImage 0).inv

/-- The actual graded reader induced by the original total projection. -/
def gradedZeroReader : (grid A B).partialTotalHomologyGradedPiece 0 0 ⟶ B :=
  ((grid A B).partialTotalHomologyGradedPieceZeroIsoImage 0).hom ≫
    image.ι (HomologicalComplex.homologyMap ((grid A B).partialTotalι 0) 0) ≫ totalZeroReader A B

@[reassoc]
theorem gradedZeroClass_read : gradedZeroClass A B ≫ gradedZeroReader A B = 𝟙 B := by
  simp only [gradedZeroClass, gradedZeroReader, Category.assoc, Iso.inv_hom_id_assoc]
  calc
    _ = stageZeroClass A B ≫ HomologicalComplex.homologyMap ((grid A B).partialTotalι 0) 0 ≫
        totalZeroReader A B := by
      simpa only [Category.assoc] using
        (stageZeroClass A B ≫= image.fac
          (HomologicalComplex.homologyMap ((grid A B).partialTotalι 0) 0)) =≫ totalZeroReader A B
    _ = 𝟙 B := by
      simpa only [Category.assoc] using
        (stageZeroClass_toTotal A B =≫ totalZeroReader A B).trans (totalZeroClass_read A B)

variable {A B}

/-- The actual cokernel graded map preserves the original class, with the
original second coefficient on its source. -/
@[reassoc]
theorem gradedZeroClass_naturality (f : A ⟶ A') (g : B ⟶ B') :
    gradedZeroClass A B ≫ partialTotalHomologyGradedMap (gridMap f g) 0 0 =
      g ≫ gradedZeroClass A' B' := by
  simp only [gradedZeroClass, Category.assoc]
  rw [partialTotalHomologyGradedPieceZeroIsoImage_inv_naturality,
    partialTotalFiniteHomologyImageMap_factor_assoc, stageZeroClass_naturality_assoc]

variable (A B)

/-- The existing actual finite comparison at the original corner and degree. -/
abbrev stableZeroIso (r : ℤ) (hr : 2 ≤ r) :
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page r (by omega)).X
        (0, 0) ≅ (grid A B).partialTotalHomologyGradedPiece 0 0 :=
  (grid A B).partialTotalStablePageHomologyGradedIso r (by omega) 0 0 (by omega) (by omega)

/-- The native finite-page class from the previously constructed original graded class. -/
def stableZeroClass (r : ℤ) (hr : 2 ≤ r) : B ⟶
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page r (by omega)).X
        (0, 0) :=
  gradedZeroClass A B ≫ (stableZeroIso A B r hr).inv

def stableZeroReader (r : ℤ) (hr : 2 ≤ r) :
    (((grid A B).partialTotalSpectralObject.spectralSequence
      CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat).page r (by omega)).X
        (0, 0) ⟶ B :=
  (stableZeroIso A B r hr).hom ≫ gradedZeroReader A B

@[reassoc]
theorem stableZeroClass_read (r : ℤ) (hr : 2 ≤ r) :
    stableZeroClass A B r hr ≫ stableZeroReader A B r hr = 𝟙 B := by
  simpa only [stableZeroClass, stableZeroReader, Category.assoc, Iso.inv_hom_id_assoc] using
    gradedZeroClass_read A B

variable {A B}

/-- The actual native finite-page map preserves the original class, through
the original finite comparison and actual cokernel graded map. -/
@[reassoc]
theorem stableZeroClass_naturality (f : A ⟶ A') (g : B ⟶ B') (r : ℤ) (hr : 2 ≤ r) :
    stableZeroClass A B r hr ≫
        ((partialTotalSpectralSequenceMap (gridMap f g)).hom r (by omega)).f (0, 0) =
      g ≫ stableZeroClass A' B' r hr := by
  apply (cancel_mono (stableZeroIso A' B' r hr).hom).1
  simp only [stableZeroClass, stableZeroIso, Category.assoc,
    partialTotalStablePageHomologyGradedIso_hom_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, gradedZeroClass_naturality]

end ModuleCat.SplitProjection
