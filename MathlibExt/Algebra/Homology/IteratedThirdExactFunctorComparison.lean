/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointCoefficientMaps
public import MathlibExt.Algebra.Homology.HeterogeneousJointExactCoefficient

/-!
# Exact coefficients of the three actual original kernel/cokernel diagrams

A zero-preserving functor retains the original three zero equations and
therefore gives actual third-kernel/cokernel comparisons. Their factorization
uses the native first-pair and third-diagram comparisons. Preservation of
these three actual diagrams earns invertibility, with no global exactness,
flatness or supplied result-isomorphism hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D] [HasBinaryProducts D] [HasBinaryCoproducts D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y Z T : C}

/-- The mapped original total inclusion earns the actual third-kernel comparison. -/
def iteratedThirdKernelComparison (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    F.obj (iteratedThirdKernel b c e) ⟶
      iteratedThirdKernel (F.map b) (F.map c) (F.map e) :=
  iteratedThirdKernelLift _ _ _ (F.map (iteratedThirdKernelι b c e))
    (by rw [← F.map_comp, iteratedThirdKernelι_first, F.map_zero])
    (by rw [← F.map_comp, iteratedThirdKernelι_second, F.map_zero])
    (by rw [← F.map_comp, iteratedThirdKernelι_third, F.map_zero])

/-- The actual third-kernel comparison retains the mapped original common source. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelComparison_ι (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelComparison F b c e ≫
        iteratedThirdKernelι (F.map b) (F.map c) (F.map e) =
      F.map (iteratedThirdKernelι b c e) := iteratedThirdKernelLift_ι _ _ _ _ _ _ _

/-- The mapped original total projection earns the native-direction third-cokernel comparison. -/
def iteratedThirdCokernelComparison (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernel (F.map b) (F.map c) (F.map e) ⟶
      F.obj (iteratedThirdCokernel b c e) :=
  iteratedThirdCokernelDesc _ _ _ (F.map (iteratedThirdCokernelπ b c e))
    (by rw [← F.map_comp, first_iteratedThirdCokernelπ, F.map_zero])
    (by rw [← F.map_comp, second_iteratedThirdCokernelπ, F.map_zero])
    (by rw [← F.map_comp, third_iteratedThirdCokernelπ, F.map_zero])

/-- The actual third-cokernel comparison retains the mapped original common target. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_comparison (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelπ (F.map b) (F.map c) (F.map e) ≫
        iteratedThirdCokernelComparison F b c e = F.map (iteratedThirdCokernelπ b c e) :=
  iteratedThirdCokernelπ_desc _ _ _ _ _ _ _

/-- The actual first-pair comparison earns the original third-kernel coefficient square. -/
theorem iteratedThirdKernelComparison_square (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    F.map (jointKernelι b c ≫ e) ≫ 𝟙 (F.obj T) =
      jointKernelComparison F b c ≫
        (jointKernelι (F.map b) (F.map c) ≫ F.map e) := by
  simp only [F.map_comp, Category.comp_id, Category.assoc, jointKernelComparison_ι_assoc]

/-- The actual first-pair cokernel comparison earns the original third-image square. -/
theorem iteratedThirdCokernelComparison_square (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    (F.map e ≫ jointCokernelπ (F.map b) (F.map c)) ≫ jointCokernelComparison F b c =
      𝟙 (F.obj T) ≫ F.map (e ≫ jointCokernelπ b c) := by
  simp only [Category.assoc, jointCokernelπ_comparison, F.map_comp, Category.id_comp]

/-- The actual third-kernel comparison factors through the two native original comparisons. -/
theorem iteratedThirdKernelComparison_factor (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelComparison F b c e =
      kernelComparison (jointKernelι b c ≫ e) F ≫
        kernel.map (F.map (jointKernelι b c ≫ e))
          (jointKernelι (F.map b) (F.map c) ≫ F.map e)
          (jointKernelComparison F b c) (𝟙 (F.obj T))
          (iteratedThirdKernelComparison_square F b c e) := by
  apply iteratedThirdKernel_hom_ext (F.map b) (F.map c) (F.map e)
  rw [iteratedThirdKernelComparison_ι]
  simp only [iteratedThirdKernelι, Category.assoc, kernel.map, kernel.lift_ι_assoc,
    kernelComparison_comp_ι, kernelComparison_comp_ι_assoc,
    jointKernelComparison_ι, jointKernelComparison_ι_assoc, F.map_comp]

/-- The actual third-cokernel comparison factors through the two dual native comparisons. -/
theorem iteratedThirdCokernelComparison_factor (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelComparison F b c e =
      cokernel.map (F.map e ≫ jointCokernelπ (F.map b) (F.map c))
          (F.map (e ≫ jointCokernelπ b c)) (𝟙 (F.obj T)) (jointCokernelComparison F b c)
          (iteratedThirdCokernelComparison_square F b c e) ≫
        cokernelComparison (e ≫ jointCokernelπ b c) F := by
  apply iteratedThirdCokernel_hom_ext (F.map b) (F.map c) (F.map e)
  rw [iteratedThirdCokernelπ_comparison]
  simp only [iteratedThirdCokernelπ, Category.assoc, cokernel.map,
    cokernel.π_desc_assoc, π_comp_cokernelComparison, π_comp_cokernelComparison_assoc,
    jointCokernelπ_comparison, jointCokernelπ_comparison_assoc, F.map_comp]

/-- The actual first-pair product/kernel and third-kernel diagrams earn exact transport. -/
theorem iteratedThirdKernelComparison_isIso (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    [PreservesLimit (pair Y Z) F] [PreservesLimit (parallelPair (prod.lift b c) 0) F]
    [PreservesLimit (parallelPair (jointKernelι b c ≫ e) 0) F] :
    IsIso (iteratedThirdKernelComparison F b c e) := by
  letI := jointKernelComparison_isIso F b c
  rw [iteratedThirdKernelComparison_factor]
  infer_instance

/-- The actual first-pair coproduct/cokernel and third-cokernel diagrams earn dual transport. -/
theorem iteratedThirdCokernelComparison_isIso (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    [PreservesColimit (pair Y Z) F] [PreservesColimit (parallelPair (coprod.desc b c) 0) F]
    [PreservesColimit (parallelPair (e ≫ jointCokernelπ b c) 0) F] :
    IsIso (iteratedThirdCokernelComparison F b c e) := by
  letI := jointCokernelComparison_isIso F b c
  rw [iteratedThirdCokernelComparison_factor]
  infer_instance

end CategoryTheory.Limits.JointEquations
