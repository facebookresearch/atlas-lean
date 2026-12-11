/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntStupidRowCutData
public import MathlibExt.Algebra.Homology.HomologicalComplex.BoundaryMapComponents

/-!
# Boundary and homology augmentations of row cuts

Applying the boundary and homology functors to the row-zero augmentation of a cut gives
morphisms from the corresponding nonnegative resolution complexes to single objects. Their
degree-zero components are the boundary and homology maps of the cut augmentation.

Outside the retained degrees both complexes vanish. At an endpoint with no incoming
differential, the boundary complex also vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v uI

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
  {I : Type uI} {c : ComplexShape I} (e : c.Embedding (.down ℤ)) [e.IsRelIff]

@[simp]
theorem rowCutBicomplex_flip_d (n m : ℤ) :
    (Q.rowCutBicomplex e).flip.d n m = stupidTruncMap (Q.bicomplex.flip.d n m) e := rfl

/-- The cut augmentation annihilates the resolution differential. -/
@[reassoc]
theorem rowCut_verticalMap_aug :
    (Q.rowCutBicomplex e).flip.d 1 0 ≫ Q.rowCutAugmentation e = 0 := by
  ext p
  exact Q.rowCut_aug_vertical_zero e p

/-- The augmentation of the cut boundary complex. -/
def rowCutBoundariesAugmentation (p : ℤ) :
    hBoundaries (Q.rowCutBicomplex e) p ⟶
      (ChainComplex.single₀ C).obj ((A.stupidTrunc e).boundaries p) :=
  (ChainComplex.toSingle₀Equiv (hBoundaries (Q.rowCutBicomplex e) p)
    ((A.stupidTrunc e).boundaries p)).symm
      ⟨boundariesMap (Q.rowCutAugmentation e) p, by
        change boundariesMap ((Q.rowCutBicomplex e).flip.d 1 0) p ≫
          boundariesMap (Q.rowCutAugmentation e) p = 0
        rw [← boundariesMap_comp, Q.rowCut_verticalMap_aug, boundariesMap_zero]⟩

/-- The augmentation of the cut homology complex. -/
def rowCutHomologyAugmentation (p : ℤ) :
    hHomologyCx (Q.rowCutBicomplex e) p ⟶
      (ChainComplex.single₀ C).obj ((A.stupidTrunc e).homology p) :=
  (ChainComplex.toSingle₀Equiv (hHomologyCx (Q.rowCutBicomplex e) p)
    ((A.stupidTrunc e).homology p)).symm
      ⟨homologyMap (Q.rowCutAugmentation e) p, by
        change homologyMap ((Q.rowCutBicomplex e).flip.d 1 0) p ≫
          homologyMap (Q.rowCutAugmentation e) p = 0
        rw [← homologyMap_comp, Q.rowCut_verticalMap_aug, homologyMap_zero]⟩

@[simp]
theorem rowCutBoundariesAugmentation_f_zero (p : ℤ) :
    (Q.rowCutBoundariesAugmentation e p).f 0 = boundariesMap (Q.rowCutAugmentation e) p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

@[simp]
theorem rowCutHomologyAugmentation_f_zero (p : ℤ) :
    (Q.rowCutHomologyAugmentation e p).f 0 = homologyMap (Q.rowCutAugmentation e) p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- The cut homology complex vanishes outside the retained degrees. -/
theorem rowCutHomologyComplex_isZero_of_notMem (p : ℤ)
    (hnot : ∀ i, e.f i ≠ p) : IsZero (hHomologyCx (Q.rowCutBicomplex e) p) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext n
  have hz : IsZero ((hHomologyCx (Q.rowCutBicomplex e) p).X n) :=
    ShortComplex.isZero_homology_of_isZero_X₂
      (((Q.bicomplex.flip.X (n : ℤ)).stupidTrunc e).sc p)
      ((Q.bicomplex.flip.X (n : ℤ)).isZero_stupidTrunc_X e p hnot)
  exact hz.eq_of_src _ _

/-- The cut boundary complex vanishes outside the retained degrees. -/
theorem rowCutBoundaryComplex_isZero_of_notMem (p : ℤ)
    (hnot : ∀ i, e.f i ≠ p) : IsZero (hBoundaries (Q.rowCutBicomplex e) p) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext n
  have hz : IsZero ((hBoundaries (Q.rowCutBicomplex e) p).X n) :=
    isZero_boundaries_of_isZero_X ((Q.bicomplex.flip.X (n : ℤ)).stupidTrunc e) p
      ((Q.bicomplex.flip.X (n : ℤ)).isZero_stupidTrunc_X e p hnot)
  exact hz.eq_of_src _ _

/-- The cut boundary complex vanishes at an endpoint whose incoming degree is omitted. -/
theorem rowCutBoundaryComplex_isZero_of_prev_notMem (p : ℤ)
    (hprev : ∀ i, e.f i ≠ (ComplexShape.down ℤ).prev p) :
    IsZero (hBoundaries (Q.rowCutBicomplex e) p) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext n
  have hz : IsZero ((hBoundaries (Q.rowCutBicomplex e) p).X n) :=
    isZero_boundaries_stupidTrunc_of_prev_notMem (Q.bicomplex.flip.X (n : ℤ)) e p hprev
  exact hz.eq_of_src _ _

section Inclusion

variable [e.IsTruncGE]

@[simp]
theorem rowCutBicomplexInclusion_flip_f (n : ℤ) :
    ((flipFunctor C (.down ℤ) (.down ℤ)).map (Q.rowCutBicomplexInclusion e)).f n =
      (Q.bicomplex.flip.X n).ιStupidTrunc e := rfl

end Inclusion

section Projection

variable [e.IsTruncLE]

@[simp]
theorem rowCutBicomplexProjection_flip_f (n : ℤ) :
    ((flipFunctor C (.down ℤ) (.down ℤ)).map (Q.rowCutBicomplexProjection e)).f n =
      (Q.bicomplex.flip.X n).πStupidTrunc e := rfl

end Projection

end CategoryTheory.CartanEilenbergResolutionInt
