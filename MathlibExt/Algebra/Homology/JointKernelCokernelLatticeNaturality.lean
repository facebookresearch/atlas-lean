/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.JointKernelPullbackModel
public import MathlibExt.Algebra.Homology.JointCokernelPushoutModel
public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientMaps

/-!
# Original coefficient naturality of the native meet and join models

Three independent original coefficient maps induce the native maps of
kernel-inclusion pullbacks and cokernel-projection pushouts. The actual
joint-equation charts commute with these native maps. Only the two
specific pullbacks or pushouts are needed; no global preservation or
supplied chart naturality square is a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z X' Y' Z' : C}

/-- The actual native pullback map agrees with original three-coefficient joint-kernel transport. -/
theorem kernelPullbackToJoint_naturality
    (b : X ⟶ Y) (c : X ⟶ Z) (b' : X' ⟶ Y') (c' : X' ⟶ Z')
    [HasPullback (kernel.ι b) (kernel.ι c)]
    [HasPullback (kernel.ι b') (kernel.ι c')]
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') :
    pullback.map (kernel.ι b) (kernel.ι c) (kernel.ι b') (kernel.ι c')
        (kernel.map b b' u v hb) (kernel.map c c' u w hc) u
        (by simp only [kernel.map, kernel.lift_ι])
        (by simp only [kernel.map, kernel.lift_ι]) ≫ kernelPullbackToJoint b' c' =
      kernelPullbackToJoint b c ≫ jointKernelMap b c b' c' u v w hb hc := by
  apply jointKernel_hom_ext b' c'
  simp only [Category.assoc, kernelPullbackToJoint_ι, kernelPullbackToJoint_ι_assoc,
    jointKernelMap_ι, kernelPullbackι, pullback.map, pullback.lift_fst_assoc,
    kernel.map, kernel.lift_ι]

/-- The actual native pushout map agrees with original three-coefficient joint-image transport. -/
theorem jointCokernelToPushout_naturality
    (b : Y ⟶ X) (c : Z ⟶ X) (b' : Y' ⟶ X') (c' : Z' ⟶ X')
    [HasPushout (cokernel.π b) (cokernel.π c)]
    [HasPushout (cokernel.π b') (cokernel.π c')]
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') :
    jointCokernelToPushout b c ≫
      pushout.map (cokernel.π b) (cokernel.π c) (cokernel.π b') (cokernel.π c')
        (cokernel.map b b' v u hb) (cokernel.map c c' w u hc) u
        (by simp only [cokernel.map, cokernel.π_desc])
        (by simp only [cokernel.map, cokernel.π_desc]) =
      jointCokernelMap b c b' c' u v w hb hc ≫ jointCokernelToPushout b' c' := by
  apply jointCokernel_hom_ext b c
  calc
    jointCokernelπ b c ≫
        (jointCokernelToPushout b c ≫
          pushout.map (cokernel.π b) (cokernel.π c) (cokernel.π b') (cokernel.π c')
            (cokernel.map b b' v u hb) (cokernel.map c c' w u hc) u
            (by simp only [cokernel.map, cokernel.π_desc])
            (by simp only [cokernel.map, cokernel.π_desc])) =
      cokernelPushoutπ b c ≫
        pushout.map (cokernel.π b) (cokernel.π c) (cokernel.π b') (cokernel.π c')
          (cokernel.map b b' v u hb) (cokernel.map c c' w u hc) u
          (by simp only [cokernel.map, cokernel.π_desc])
          (by simp only [cokernel.map, cokernel.π_desc]) := by
      rw [← Category.assoc, jointCokernelπ_toPushout]
    _ = u ≫ cokernelPushoutπ b' c' := by
      rw [cokernelPushoutπ, Category.assoc, pushout.map, pushout.inl_desc,
        ← Category.assoc, cokernel.map, cokernel.π_desc, Category.assoc]
      rfl
    _ = jointCokernelπ b c ≫
        (jointCokernelMap b c b' c' u v w hb hc ≫ jointCokernelToPushout b' c') := by
      rw [← Category.assoc, jointCokernelπ_map, Category.assoc, jointCokernelπ_toPushout]

end CategoryTheory.Limits.JointEquations
