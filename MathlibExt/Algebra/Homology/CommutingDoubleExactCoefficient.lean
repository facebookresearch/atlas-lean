/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleCoefficientComparison

/-!
# Exact coefficient transport from the two actual kernel/cokernel diagrams

The comparison factors through the two native single-kernel or single-cokernel
comparisons. The original native comparison naturality supplies the intervening
operator square. Preservation of these two actual parallel-pair diagrams makes
the comparison invertible. No result isomorphism or preservation of all kernels
or cokernels is supplied as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {X : C}

/-- Native single-kernel comparison naturality gives the actual restricted-operator square. -/
private theorem kernelRestrictionComparison_square
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    F.map (kernel.map b b c c h) ≫ kernelComparison b F =
      kernelComparison b F ≫
        kernel.map (F.map b) (F.map b) (F.map c) (F.map c)
          (mapOperatorCommutes F b c h) :=
  (kernelComparison_comp_kernel_map b F b c c h).symm

/-- Native single-cokernel comparison naturality gives the actual descended-operator square. -/
private theorem cokernelRestrictionComparison_square
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    cokernel.map (F.map b) (F.map b) (F.map c) (F.map c)
        (mapOperatorCommutes F b c h) ≫ cokernelComparison b F =
      cokernelComparison b F ≫ F.map (cokernel.map b b c c h) :=
  cokernel_map_comp_cokernelComparison b F b c c h

/-- The actual double-kernel comparison is the composite of original native comparisons. -/
theorem doubleKernelComparison_factor (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelComparison F b c h =
      kernelComparison (kernel.map b b c c h) F ≫
        kernel.map (F.map (kernel.map b b c c h))
          (kernel.map (F.map b) (F.map b) (F.map c) (F.map c)
            (mapOperatorCommutes F b c h))
          (kernelComparison b F) (kernelComparison b F)
          (kernelRestrictionComparison_square F b c h) := by
  let k := kernel.map b b c c h
  let k' := kernel.map (F.map b) (F.map b) (F.map c) (F.map c)
    (mapOperatorCommutes F b c h)
  let e := kernelComparison b F
  let m := kernel.map (F.map k) k' e e (kernelRestrictionComparison_square F b c h)
  apply doubleKernel_hom_ext _ _ _
  rw [doubleKernelComparison_ι]
  change F.map (kernel.ι k ≫ kernel.ι b) =
    (kernelComparison k F ≫ m) ≫ (kernel.ι k' ≫ kernel.ι (F.map b))
  symm
  calc
    (kernelComparison k F ≫ m) ≫ (kernel.ι k' ≫ kernel.ι (F.map b)) =
        kernelComparison k F ≫ ((m ≫ kernel.ι k') ≫ kernel.ι (F.map b)) := by
      simp only [Category.assoc]
    _ = kernelComparison k F ≫
        ((kernel.ι (F.map k) ≫ e) ≫ kernel.ι (F.map b)) := by
      dsimp only [m]
      rw [kernel.map, kernel.lift_ι]
    _ = (kernelComparison k F ≫ kernel.ι (F.map k)) ≫
        (e ≫ kernel.ι (F.map b)) := by simp only [Category.assoc]
    _ = F.map (kernel.ι k) ≫ F.map (kernel.ι b) := by
      dsimp only [e]
      rw [kernelComparison_comp_ι, kernelComparison_comp_ι]
    _ = F.map (kernel.ι k ≫ kernel.ι b) := (F.map_comp _ _).symm

/-- The actual double-cokernel comparison factors through original native comparisons. -/
theorem doubleCokernelComparison_factor (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelComparison F b c h =
      cokernel.map
          (cokernel.map (F.map b) (F.map b) (F.map c) (F.map c)
            (mapOperatorCommutes F b c h))
          (F.map (cokernel.map b b c c h))
          (cokernelComparison b F) (cokernelComparison b F)
          (cokernelRestrictionComparison_square F b c h) ≫
        cokernelComparison (cokernel.map b b c c h) F := by
  let k := cokernel.map b b c c h
  let k' := cokernel.map (F.map b) (F.map b) (F.map c) (F.map c)
    (mapOperatorCommutes F b c h)
  let e := cokernelComparison b F
  let m := cokernel.map k' (F.map k) e e (cokernelRestrictionComparison_square F b c h)
  apply doubleCokernel_hom_ext _ _ _
  rw [doubleCokernelπ_comparison]
  change F.map (cokernel.π b ≫ cokernel.π k) =
    (cokernel.π (F.map b) ≫ cokernel.π k') ≫ (m ≫ cokernelComparison k F)
  symm
  calc
    (cokernel.π (F.map b) ≫ cokernel.π k') ≫ (m ≫ cokernelComparison k F) =
        cokernel.π (F.map b) ≫ ((cokernel.π k' ≫ m) ≫ cokernelComparison k F) := by
      simp only [Category.assoc]
    _ = cokernel.π (F.map b) ≫
        ((e ≫ cokernel.π (F.map k)) ≫ cokernelComparison k F) := by
      dsimp only [m]
      rw [cokernel.map, cokernel.π_desc]
    _ = (cokernel.π (F.map b) ≫ e) ≫
        (cokernel.π (F.map k) ≫ cokernelComparison k F) := by
      simp only [Category.assoc]
    _ = F.map (cokernel.π b) ≫ F.map (cokernel.π k) := by
      dsimp only [e]
      rw [π_comp_cokernelComparison, π_comp_cokernelComparison]
    _ = F.map (cokernel.π b ≫ cokernel.π k) := (F.map_comp _ _).symm

/-- Preservation of the two actual kernel diagrams makes the double comparison an Iso. -/
theorem doubleKernelComparison_isIso
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    [PreservesLimit (parallelPair b 0) F]
    [PreservesLimit (parallelPair (kernel.map b b c c h) 0) F] :
    IsIso (doubleKernelComparison F b c h) := by
  rw [doubleKernelComparison_factor]
  infer_instance

/-- Preservation of the two actual cokernel diagrams makes the double comparison an Iso. -/
theorem doubleCokernelComparison_isIso
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    [PreservesColimit (parallelPair b 0) F]
    [PreservesColimit (parallelPair (cokernel.map b b c c h) 0) F] :
    IsIso (doubleCokernelComparison F b c h) := by
  rw [doubleCokernelComparison_factor]
  infer_instance

/-- The exact kernel coefficient Iso is the actual proved native double comparison. -/
def doubleKernelCoefficientIso
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    [PreservesLimit (parallelPair b 0) F]
    [PreservesLimit (parallelPair (kernel.map b b c c h) 0) F] :
    F.obj (doubleKernel b c h) ≅
      doubleKernel (F.map b) (F.map c) (mapOperatorCommutes F b c h) := by
  letI := doubleKernelComparison_isIso F b c h
  exact asIso (doubleKernelComparison F b c h)

/-- The exact cokernel coefficient Iso keeps the actual native comparison direction. -/
def doubleCokernelCoefficientIso
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    [PreservesColimit (parallelPair b 0) F]
    [PreservesColimit (parallelPair (cokernel.map b b c c h) 0) F] :
    doubleCokernel (F.map b) (F.map c) (mapOperatorCommutes F b c h) ≅
      F.obj (doubleCokernel b c h) := by
  letI := doubleCokernelComparison_isIso F b c h
  exact asIso (doubleCokernelComparison F b c h)

end CategoryTheory.Limits.CommutingOperators
