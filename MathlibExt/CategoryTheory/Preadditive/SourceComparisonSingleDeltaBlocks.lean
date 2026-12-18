/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceComparisonCanonicalSequences
public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeSingleDeltaCharts

/-!
# Intrinsic connecting maps in original source-comparison blocks

In any preadditive C, use the given retract arrow h, Ring A/B,
centralizer actions ρ,σ, coefficient map χ and actual v intertwining.
The existing original comparison has genuine kernel/range and range/cokernel
short exact sequences. Their existing block isomorphisms give native δ maps
in the product of the small comparison kernel and source-kernel comparison,
and in the product of their cokernel quotients.

Only the coefficient module category needs a native derived category.
The original C may be merely preadditive, and all opposite coefficient order
is inherited from the canonical source-comparison APIs.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB t

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  [HasDerivedCategory.{t} (ModuleCat.{vC} Aᵐᵒᵖ)]

/-- **The original comparison kernel/range extension has a native kernel-block δ.**
For the given preadditive C,retract arrow h,centralizer coefficients ρ,σ,χ,
actual hv and target Z, set SK=sourceComparisonKernelRangeSequenceFunctor.obj Z.
Its original first block is ker(small comparison)×ker(source-kernel comparison).
The map starts at SK.X₃[0] and lands at this actual block shifted +1;
the block hom postcomposes the native δSK.

Source: derived here.
-/
def sourceComparisonKernelBlockSingleDelta (Z : C) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
        ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).X₃ ⟶
      ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
        (ModuleCat.of Aᵐᵒᵖ ((smallerSourceComparison h ρ σ χ hv Z).ker ×
          (sourceKernelComparison Z h ρ σ χ hv).ker)))⟦(1 : ℤ)⟧ := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact singleDeltaInCharts (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv Z)
    (sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv Z) (Iso.refl _)

/-- **The original comparison range/cokernel extension has a native quotient-block δ.**
For the same h,ρ,σ,χ,hv and Z, let SQ be the existing range/cokernel SES.
Its preferred last block is the small-comparison cokernel times the
source-kernel-comparison cokernel. The block inverse acts at the source,
and δSQ lands in the original range SQ.X₁ shifted +1.

Source: derived here.
-/
def sourceComparisonCokernelBlockSingleDelta (Z : C) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
        (ModuleCat.of Aᵐᵒᵖ (((X ⟶ Z) ⧸ (smallerSourceComparison h ρ σ χ hv Z).range) ×
          ((restrictSourceCoefficients h.left Z ρ).ker ⧸
            (sourceKernelComparison Z h ρ σ χ hv).range))) ⟶
      ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
        ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).obj Z).X₁)⟦(1 : ℤ)⟧ := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact singleDeltaInCharts (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv Z)
    (Iso.refl _) (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv Z)

/-- **An actual target morphism gives the original kernel-block connecting square.**
For g:Z→W in the original preadditive C, SK.map g is the existing SES morphism.
Its first component is transported through the actual kernel block isomorphisms,
while its third component remains the original range map. They intertwine
the two kernel-block δ maps, with the native +1 shift on the first component.

Source: derived here.
-/
theorem sourceComparisonKernelBlockSingleDelta_naturality {Z W : C} (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    sourceComparisonKernelBlockSingleDelta h ρ σ χ hv Z ≫
        ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
          ((sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv Z).inv ≫
            ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).map g).τ₁ ≫
              (sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv W).hom))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
          ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).map g).τ₃ ≫
        sourceComparisonKernelBlockSingleDelta h ρ σ χ hv W := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  simpa only [sourceComparisonKernelBlockSingleDelta, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using
      singleDeltaInCharts_naturality
        (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv Z)
        (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv W)
        ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).map g)
        (sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv Z) (Iso.refl _)
        (sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv W) (Iso.refl _)

/-- **An actual target morphism gives the original cokernel-block connecting square.**
For g:Z→W, use SQ.map g of the same existing range/cokernel sequence functor.
The third component is transported through the actual quotient block charts,
and the first component remains the original range map. Their native square
keeps the source block unshifted and the range target shifted +1.

Source: derived here.
-/
theorem sourceComparisonCokernelBlockSingleDelta_naturality {Z W : C} (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    sourceComparisonCokernelBlockSingleDelta h ρ σ χ hv Z ≫
        ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
          ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).map g).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
          ((sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv Z).inv ≫
            ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).map g).τ₃ ≫
              (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv W).hom) ≫
        sourceComparisonCokernelBlockSingleDelta h ρ σ χ hv W := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  simpa only [sourceComparisonCokernelBlockSingleDelta, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using
      singleDeltaInCharts_naturality
        (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv Z)
        (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv W)
        ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).map g)
        (Iso.refl _) (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv Z)
        (Iso.refl _) (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv W)

/-- **The original kernel block detects splitting without changing the comparison.**
For the actual h,ρ,σ,χ,hv and target Z, the kernel-block δ vanishes iff
sourceComparisonKernelRangeSequenceFunctor.obj Z has an actual splitting.
All four opposite-module coefficient instances are the original ones, and
the criterion cancels the existing block isomorphism only.

Source: derived here.
-/
theorem sourceComparisonKernelBlockSingleDelta_eq_zero_iff (Z : C) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    sourceComparisonKernelBlockSingleDelta h ρ σ χ hv Z = 0 ↔
      Nonempty ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).Splitting := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact singleDeltaInCharts_eq_zero_iff_splitting _ _ _

/-- **The original quotient block detects the same range/cokernel splitting obstruction.**
For the actual h,ρ,σ,χ,hv and Z, the cokernel-block δ is zero iff the
original sourceComparisonRangeCokernelSequenceFunctor.obj Z splits. The
native derived context belongs only to ModuleCat Aᵐᵒᵖ; C remains preadditive.

Source: derived here.
-/
theorem sourceComparisonCokernelBlockSingleDelta_eq_zero_iff (Z : C) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    sourceComparisonCokernelBlockSingleDelta h ρ σ χ hv Z = 0 ↔
      Nonempty ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).obj Z).Splitting := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  exact singleDeltaInCharts_eq_zero_iff_splitting _ _ _

end CategoryTheory.Limits.WeightedKernel
