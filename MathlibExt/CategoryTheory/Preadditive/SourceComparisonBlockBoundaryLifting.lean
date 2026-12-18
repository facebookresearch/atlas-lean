/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceComparisonSingleDeltaBlocks
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryChartNaturality

/-!
# Higher boundary lifting in the actual original comparison blocks

For arbitrary preadditive C and the given retract arrow, centralizer actions
and coefficient map, the existing kernel/range and range/cokernel sequences
are genuinely short exact over the opposite coefficient ring. Their actual
kernel and quotient block isomorphisms present the all-integer boundary lifting
obstruction in the original block coordinates. The middle-object witnesses
remain those of the same canonical comparison sequences.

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
  (Z : C) (P : DerivedCategory (ModuleCat.{vC} Aᵐᵒᵖ))
  (n m : ℤ) (hnm : n + 1 = m)

/-- **The original kernel-block higher boundary retains actual original range lifts.**
For the given h,ρ,σ,χ,hv,Z, let SK be its existing kernel/range SES and
bK its actual first block iso. A third-object class has zero native boundary
in bK coordinates iff it lifts through the same original SK.g from SK.X₂.
The source remains SK.X₃ and only the shifted kernel target chart changes.

Source: derived here.
-/
theorem sourceComparisonKernelBlockBoundary_eq_zero_iff_lift :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : P ⟶ ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
      ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).X₃)⟦n⟧,
    singleDeltaBoundaryInCharts
        (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv Z)
        (sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv Z) (Iso.refl _)
          P n m hnm x = 0 ↔
      ∃ y : P ⟶ ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
        ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).X₂)⟦n⟧,
        y ≫ ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
          ((sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).obj Z).g)⟦n⟧' = x := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro x
  simpa only [Iso.refl_hom, Functor.map_id, Category.comp_id] using
    singleDeltaBoundaryInCharts_eq_zero_iff_original_lift
      (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv Z)
      (sourceComparisonKernelRangeSequence_blockIso h ρ σ χ hv Z) (Iso.refl _)
        P n m hnm x

/-- **The original quotient-block higher boundary retains actual original middle lifts.**
For the same inputs, let SQ be the original range/cokernel SES and bQ its
preferred quotient block iso. A class in that block has zero native boundary
iff it is y;single(SQ.g)[n];single(bQ)[n] for an actual y on SQ.X₂.
This keeps the original quotient variance and native all-integer index relation.

Source: derived here.
-/
theorem sourceComparisonCokernelBlockBoundary_eq_zero_iff_lift :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : P ⟶ ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
      (ModuleCat.of Aᵐᵒᵖ (((X ⟶ Z) ⧸ (smallerSourceComparison h ρ σ χ hv Z).range) ×
        ((restrictSourceCoefficients h.left Z ρ).ker ⧸
          (sourceKernelComparison Z h ρ σ χ hv).range))))⟦n⟧,
    singleDeltaBoundaryInCharts
        (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv Z)
        (Iso.refl _) (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv Z)
          P n m hnm x = 0 ↔
      ∃ y : P ⟶ ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).obj
        ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).obj Z).X₂)⟦n⟧,
        y ≫ ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
          ((sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).obj Z).g)⟦n⟧' ≫
          ((singleFunctor (ModuleCat.{vC} Aᵐᵒᵖ) 0).map
            (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv Z).hom)⟦n⟧' = x := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro x
  exact singleDeltaBoundaryInCharts_eq_zero_iff_original_lift
    (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv Z)
    (Iso.refl _) (sourceComparisonRangeCokernelSequence_blockIso h ρ σ χ hv Z)
      P n m hnm x

end CategoryTheory.Limits.WeightedKernel
