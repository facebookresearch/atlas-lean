/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleCoefficientNaturality

/-!
# Composition and order coherence of actual double-operator coefficient maps

Two category coefficients compose in their original order on the actual
double-kernel comparison and in the native reversed comparison direction
on double cokernels. Both comparisons commute with operator order interchange.
The original total inclusion/projection determines every equality, so none of
these squares is an assumed naturality or preservation outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD uE vE

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  [HasKernels E] [HasCokernels E]
  (F : C ⥤ D) (G : D ⥤ E) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  {X : C}

/-- The original category coefficients compose on the actual double-kernel comparison. -/
theorem doubleKernelComparison_comp (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelComparison (F ⋙ G) b c h =
      G.map (doubleKernelComparison F b c h) ≫
        doubleKernelComparison G (F.map b) (F.map c) (mapOperatorCommutes F b c h) := by
  apply doubleKernel_hom_ext _ _ _
  simp only [Category.assoc, doubleKernelComparison_ι, ← G.map_comp,
    doubleKernelComparison_ι]

/-- The actual double-cokernel comparison respects the native coefficient composition order. -/
theorem doubleCokernelComparison_comp (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelComparison (F ⋙ G) b c h =
      doubleCokernelComparison G (F.map b) (F.map c) (mapOperatorCommutes F b c h) ≫
        G.map (doubleCokernelComparison F b c h) := by
  apply doubleCokernel_hom_ext _ _ _
  simp only [← Category.assoc, doubleCokernelπ_comparison, ← G.map_comp,
    doubleCokernelπ_comparison]

/-- The actual kernel comparison commutes with the earned original operator-order interchange. -/
theorem doubleKernelComparison_swap (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    F.map (doubleKernelSwap b c h) ≫ doubleKernelComparison F c b h.symm =
      doubleKernelComparison F b c h ≫
        doubleKernelSwap (F.map b) (F.map c) (mapOperatorCommutes F b c h) := by
  apply doubleKernel_hom_ext _ _ _
  simp only [Category.assoc, doubleKernelComparison_ι, doubleKernelSwap_ι,
    ← F.map_comp, doubleKernelSwap_ι]

/-- The actual cokernel comparison commutes with the earned original order interchange. -/
theorem doubleCokernelComparison_swap (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelSwap (F.map b) (F.map c) (mapOperatorCommutes F b c h) ≫
        doubleCokernelComparison F c b h.symm =
      doubleCokernelComparison F b c h ≫ F.map (doubleCokernelSwap b c h) := by
  apply doubleCokernel_hom_ext _ _ _
  simp only [← Category.assoc, doubleCokernelπ_swap, doubleCokernelπ_comparison,
    ← F.map_comp, doubleCokernelπ_swap]

end CategoryTheory.Limits.CommutingOperators
