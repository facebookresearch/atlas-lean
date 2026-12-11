/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowCutResolutions
public import MathlibExt.Algebra.Homology.CochainComplex.IntegerStupidRowCuts

/-!
# Cartan–Eilenberg resolutions of integer row cuts

The cut bicomplexes with their induced augmentations are Cartan–Eilenberg resolutions of the
corresponding input cuts. Their boundary and homology resolution fields come from the interior
comparison isomorphisms, the cycle and opcycle endpoint resolutions, and the zero complexes
outside the cut.

The inclusions and projections commute with the input augmentations. Passing to opposite
complexes gives the cochain lower inclusion and upper quotient.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The upper row cut with its boundary and homology projective resolutions. -/
def upperRowCut (b : ℤ) : CartanEilenbergResolutionInt (A.stupidTrunc (ComplexShape.embeddingUpIntLE b).op) where
  bicomplex := Q.rowCutBicomplex (ComplexShape.embeddingUpIntLE b).op
  vanishes := Q.rowCut_vanishes (ComplexShape.embeddingUpIntLE b).op
  col_zero := Q.rowCut_col_zero (ComplexShape.embeddingUpIntLE b).op
  projective := Q.rowCut_projective (ComplexShape.embeddingUpIntLE b).op
  aug := Q.rowCutAugmentation (ComplexShape.embeddingUpIntLE b).op
  aug_vertical_zero := Q.rowCut_aug_vertical_zero (ComplexShape.embeddingUpIntLE b).op
  boundariesAug := Q.rowCutBoundariesAugmentation (ComplexShape.embeddingUpIntLE b).op
  homologyAug := Q.rowCutHomologyAugmentation (ComplexShape.embeddingUpIntLE b).op
  boundaries_aug_zero := Q.rowCutBoundariesAugmentation_f_zero (ComplexShape.embeddingUpIntLE b).op
  homology_aug_zero := Q.rowCutHomologyAugmentation_f_zero (ComplexShape.embeddingUpIntLE b).op
  boundaries_resolution p := ⟨Q.upperRowCutBoundaryResolution b p, Q.upperRowCutBoundaryResolution_data b p⟩
  homology_resolution p := ⟨Q.upperRowCutHomologyResolution b p, Q.upperRowCutHomologyResolution_data b p⟩

/-- The lower row cut with its boundary and homology projective resolutions. -/
def lowerRowCut (a : ℤ) : CartanEilenbergResolutionInt (A.stupidTrunc (ComplexShape.embeddingUpIntGE a).op) where
  bicomplex := Q.rowCutBicomplex (ComplexShape.embeddingUpIntGE a).op
  vanishes := Q.rowCut_vanishes (ComplexShape.embeddingUpIntGE a).op
  col_zero := Q.rowCut_col_zero (ComplexShape.embeddingUpIntGE a).op
  projective := Q.rowCut_projective (ComplexShape.embeddingUpIntGE a).op
  aug := Q.rowCutAugmentation (ComplexShape.embeddingUpIntGE a).op
  aug_vertical_zero := Q.rowCut_aug_vertical_zero (ComplexShape.embeddingUpIntGE a).op
  boundariesAug := Q.rowCutBoundariesAugmentation (ComplexShape.embeddingUpIntGE a).op
  homologyAug := Q.rowCutHomologyAugmentation (ComplexShape.embeddingUpIntGE a).op
  boundaries_aug_zero := Q.rowCutBoundariesAugmentation_f_zero (ComplexShape.embeddingUpIntGE a).op
  homology_aug_zero := Q.rowCutHomologyAugmentation_f_zero (ComplexShape.embeddingUpIntGE a).op
  boundaries_resolution p := ⟨Q.lowerRowCutBoundaryResolution a p, Q.lowerRowCutBoundaryResolution_data a p⟩
  homology_resolution p := ⟨Q.lowerRowCutHomologyResolution a p, Q.lowerRowCutHomologyResolution_data a p⟩

@[simp]
theorem upperRowCut_bicomplex (b : ℤ) :
    (Q.upperRowCut b).bicomplex = Q.rowCutBicomplex (ComplexShape.embeddingUpIntLE b).op := rfl

@[simp]
theorem lowerRowCut_bicomplex (a : ℤ) :
    (Q.lowerRowCut a).bicomplex = Q.rowCutBicomplex (ComplexShape.embeddingUpIntGE a).op := rfl

@[simp]
theorem upperRowCut_aug (b : ℤ) :
    (Q.upperRowCut b).aug = Q.rowCutAugmentation (ComplexShape.embeddingUpIntLE b).op := rfl

@[simp]
theorem lowerRowCut_aug (a : ℤ) :
    (Q.lowerRowCut a).aug = Q.rowCutAugmentation (ComplexShape.embeddingUpIntGE a).op := rfl

/-- The upper-cut bicomplex inclusion commutes with the input augmentation. -/
@[reassoc]
theorem upperRowCut_inclusion_aug (b : ℤ) :
    colZeroMap (Q.rowCutBicomplexInclusion (ComplexShape.embeddingUpIntLE b).op) ≫ Q.aug =
      (Q.upperRowCut b).aug ≫ A.ιStupidTrunc (ComplexShape.embeddingUpIntLE b).op :=
  Q.rowCutBicomplexInclusion_aug (ComplexShape.embeddingUpIntLE b).op

/-- The lower-cut bicomplex projection commutes with the input augmentation. -/
@[reassoc]
theorem lowerRowCut_projection_aug (a : ℤ) :
    colZeroMap (Q.rowCutBicomplexProjection (ComplexShape.embeddingUpIntGE a).op) ≫
        (Q.lowerRowCut a).aug = Q.aug ≫ A.πStupidTrunc (ComplexShape.embeddingUpIntGE a).op :=
  Q.rowCutBicomplexProjection_aug (ComplexShape.embeddingUpIntGE a).op

end CategoryTheory.CartanEilenbergResolutionInt

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)

/-- The opposite-chain resolution of the cochain upper quotient in degrees below `a`. -/
def stupidUpperRowCutResolution (a : ℤ) :
    InjectiveCartanEilenbergResolutionInt (A.stupidUpperRowCut a) :=
  Q.upperRowCut (a - 1)

/-- The opposite-chain resolution of the cochain lower cut in degrees at least `a`. -/
def stupidLowerRowCutResolution (a : ℤ) :
    InjectiveCartanEilenbergResolutionInt (A.stupidLowerRowCut a) :=
  Q.lowerRowCut a

@[simp]
theorem stupidUpperRowCutResolution_bicomplex (a : ℤ) :
    (Q.stupidUpperRowCutResolution a).bicomplex =
      Q.rowCutBicomplex (ComplexShape.embeddingUpIntLE (a - 1)).op := rfl

@[simp]
theorem stupidLowerRowCutResolution_bicomplex (a : ℤ) :
    (Q.stupidLowerRowCutResolution a).bicomplex =
      Q.rowCutBicomplex (ComplexShape.embeddingUpIntGE a).op := rfl

@[simp]
theorem stupidUpperRowCutResolution_aug (a : ℤ) :
    (Q.stupidUpperRowCutResolution a).aug =
      Q.rowCutAugmentation (ComplexShape.embeddingUpIntLE (a - 1)).op := rfl

@[simp]
theorem stupidLowerRowCutResolution_aug (a : ℤ) :
    (Q.stupidLowerRowCutResolution a).aug =
      Q.rowCutAugmentation (ComplexShape.embeddingUpIntGE a).op := rfl

end CochainComplex.InjectiveCartanEilenbergResolutionInt
