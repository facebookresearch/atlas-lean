/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowCutAugmentations

/-!
# Maps of boundary and homology resolution columns

A bicomplex morphism induces maps of its boundary and homology columns after restriction to
nonnegative resolution degrees. The column maps for a row-cut inclusion or projection commute
with the induced augmentations.

The augmentation squares use the corresponding maps of the input single objects in degree
zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {P Q : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}

/-- The homology-column map of a bicomplex morphism, restricted to nonnegative resolution
degrees. -/
def hHomologyColumnMap (w : P ⟶ Q) (p : ℤ) : hHomologyCx P p ⟶ hHomologyCx Q p :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).map
    (verticalHomologyComplexMapOfShapes ((flipFunctor C (.down ℤ) (.down ℤ)).map w) p)

@[simp]
theorem hHomologyColumnMap_f (w : P ⟶ Q) (p : ℤ) (n : ℕ) :
    (hHomologyColumnMap w p).f n =
      homologyMap (((flipFunctor C (.down ℤ) (.down ℤ)).map w).f (n : ℤ)) p := rfl

/-- The boundary-column map induced by the boundary kernels in each resolution degree. -/
def hBoundaryColumnMap (w : P ⟶ Q) (p : ℤ) : hBoundaries P p ⟶ hBoundaries Q p where
  f n := boundariesMap (((flipFunctor C (.down ℤ) (.down ℤ)).map w).f (n : ℤ)) p
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    simpa only [hBoundaries, ChainComplex.of_d, boundariesMap_comp] using
      congrArg (fun f => boundariesMap f p)
        (((flipFunctor C (.down ℤ) (.down ℤ)).map w).comm ((j + 1 : ℕ) : ℤ) (j : ℤ))

@[simp]
theorem hBoundaryColumnMap_f (w : P ⟶ Q) (p : ℤ) (n : ℕ) :
    (hBoundaryColumnMap w p).f n =
      boundariesMap (((flipFunctor C (.down ℤ) (.down ℤ)).map w).f (n : ℤ)) p := rfl

end HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

open HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)
  {I : Type uI} {c : ComplexShape I} (e : c.Embedding (.down ℤ)) [e.IsRelIff]

section Inclusion

variable [e.IsTruncGE]

/-- The homology-column inclusion commutes with the cut augmentation and the input inclusion. -/
@[reassoc]
theorem rowCutHomologyInclusionMap_augmentation (p : ℤ) :
    hHomologyColumnMap (Q.rowCutBicomplexInclusion e) p ≫ Q.homologyAug p =
      Q.rowCutHomologyAugmentation e p ≫
        (ChainComplex.single₀ C).map (homologyMap (A.ιStupidTrunc e) p) := by
  apply (ChainComplex.toSingle₀Equiv (hHomologyCx (Q.rowCutBicomplex e) p)
    (A.homology p)).injective
  apply Subtype.ext
  change (hHomologyColumnMap (Q.rowCutBicomplexInclusion e) p).f 0 ≫ (Q.homologyAug p).f 0 =
    (Q.rowCutHomologyAugmentation e p).f 0 ≫
      ((ChainComplex.single₀ C).map (homologyMap (A.ιStupidTrunc e) p)).f 0
  rw [hHomologyColumnMap_f, Q.homology_aug_zero, Q.rowCutHomologyAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero]
  simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f p)
    (Q.rowCutBicomplexInclusion_aug e)

/-- The boundary-column inclusion commutes with the cut augmentation and the input boundary
map. -/
@[reassoc]
theorem rowCutBoundaryInclusionMap_augmentation (p : ℤ) :
    hBoundaryColumnMap (Q.rowCutBicomplexInclusion e) p ≫ Q.boundariesAug p =
      Q.rowCutBoundariesAugmentation e p ≫
        (ChainComplex.single₀ C).map (boundariesMap (A.ιStupidTrunc e) p) := by
  apply (ChainComplex.toSingle₀Equiv (hBoundaries (Q.rowCutBicomplex e) p)
    (A.boundaries p)).injective
  apply Subtype.ext
  change (hBoundaryColumnMap (Q.rowCutBicomplexInclusion e) p).f 0 ≫ (Q.boundariesAug p).f 0 =
    (Q.rowCutBoundariesAugmentation e p).f 0 ≫
      ((ChainComplex.single₀ C).map (boundariesMap (A.ιStupidTrunc e) p)).f 0
  rw [hBoundaryColumnMap_f, Q.boundaries_aug_zero, Q.rowCutBoundariesAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero]
  simpa only [boundariesMap_comp] using congrArg (fun f => boundariesMap f p)
    (Q.rowCutBicomplexInclusion_aug e)

end Inclusion

section Projection

variable [e.IsTruncLE]

/-- The homology-column projection commutes with the cut augmentation and the input
projection. -/
@[reassoc]
theorem rowCutHomologyProjectionMap_augmentation (p : ℤ) :
    hHomologyColumnMap (Q.rowCutBicomplexProjection e) p ≫ Q.rowCutHomologyAugmentation e p =
      Q.homologyAug p ≫ (ChainComplex.single₀ C).map (homologyMap (A.πStupidTrunc e) p) := by
  apply (ChainComplex.toSingle₀Equiv (hHomologyCx Q.bicomplex p)
    ((A.stupidTrunc e).homology p)).injective
  apply Subtype.ext
  change (hHomologyColumnMap (Q.rowCutBicomplexProjection e) p).f 0 ≫
      (Q.rowCutHomologyAugmentation e p).f 0 =
    (Q.homologyAug p).f 0 ≫
      ((ChainComplex.single₀ C).map (homologyMap (A.πStupidTrunc e) p)).f 0
  rw [hHomologyColumnMap_f, Q.rowCutHomologyAugmentation_f_zero,
    Q.homology_aug_zero, ChainComplex.single₀_map_f_zero]
  simpa only [homologyMap_comp] using congrArg (fun f => homologyMap f p)
    (Q.rowCutBicomplexProjection_aug e)

/-- The boundary-column projection commutes with the cut augmentation and the input boundary
projection. -/
@[reassoc]
theorem rowCutBoundaryProjectionMap_augmentation (p : ℤ) :
    hBoundaryColumnMap (Q.rowCutBicomplexProjection e) p ≫ Q.rowCutBoundariesAugmentation e p =
      Q.boundariesAug p ≫ (ChainComplex.single₀ C).map (boundariesMap (A.πStupidTrunc e) p) := by
  apply (ChainComplex.toSingle₀Equiv (hBoundaries Q.bicomplex p)
    ((A.stupidTrunc e).boundaries p)).injective
  apply Subtype.ext
  change (hBoundaryColumnMap (Q.rowCutBicomplexProjection e) p).f 0 ≫
      (Q.rowCutBoundariesAugmentation e p).f 0 =
    (Q.boundariesAug p).f 0 ≫
      ((ChainComplex.single₀ C).map (boundariesMap (A.πStupidTrunc e) p)).f 0
  rw [hBoundaryColumnMap_f, Q.rowCutBoundariesAugmentation_f_zero,
    Q.boundaries_aug_zero, ChainComplex.single₀_map_f_zero]
  simpa only [boundariesMap_comp] using congrArg (fun f => boundariesMap f p)
    (Q.rowCutBicomplexProjection_aug e)

end Projection
end CategoryTheory.CartanEilenbergResolutionInt
