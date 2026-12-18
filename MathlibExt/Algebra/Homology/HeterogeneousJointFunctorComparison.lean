/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientMaps

/-!
# Actual coefficient functors on original heterogeneous joint equations

A zero-preserving functor maps both original zero equations and therefore
gives the actual native-direction joint-kernel/cokernel comparisons. Their
characteristics use original source inclusions and target projections.
Preservation of a product or a kernel is not assumed for these maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [HasKernels D] [HasCokernels D] [HasBinaryProducts D] [HasBinaryCoproducts D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y Z : C}

/-- The mapped original inclusion earns the actual joint-kernel coefficient comparison. -/
def jointKernelComparison (b : X ⟶ Y) (c : X ⟶ Z) :
    F.obj (jointKernel b c) ⟶ jointKernel (F.map b) (F.map c) :=
  jointKernelLift _ _ (F.map (jointKernelι b c))
    (by rw [← F.map_comp, jointKernelι_first, F.map_zero])
    (by rw [← F.map_comp, jointKernelι_second, F.map_zero])

/-- The actual kernel coefficient comparison retains the mapped original source inclusion. -/
@[reassoc (attr := simp)]
theorem jointKernelComparison_ι (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernelComparison F b c ≫ jointKernelι (F.map b) (F.map c) =
      F.map (jointKernelι b c) := jointKernelLift_ι _ _ _ _ _

/-- The mapped original projection earns the actual joint-cokernel coefficient comparison. -/
def jointCokernelComparison (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernel (F.map b) (F.map c) ⟶ F.obj (jointCokernel b c) :=
  jointCokernelDesc _ _ (F.map (jointCokernelπ b c))
    (by rw [← F.map_comp, first_jointCokernelπ, F.map_zero])
    (by rw [← F.map_comp, second_jointCokernelπ, F.map_zero])

/-- The actual cokernel coefficient comparison retains the mapped original target projection. -/
@[reassoc (attr := simp)]
theorem jointCokernelπ_comparison (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelπ (F.map b) (F.map c) ≫ jointCokernelComparison F b c =
      F.map (jointCokernelπ b c) := jointCokernelπ_desc _ _ _ _ _

end CategoryTheory.Limits.JointEquations
