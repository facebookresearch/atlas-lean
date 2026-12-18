/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointKernel
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The actual joint kernel is the pullback of original kernel inclusions

Only the actual pullback of the two native kernel inclusions is required.
Its common source inclusion is killed by the two original heterogeneous
equations. The joint kernel and that pullback therefore have mutually
inverse original universal maps. This is the categorical meet model, not
a supplied intersection or comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasBinaryProducts C] {X Y Z : C}
  (b : X ⟶ Y) (c : X ⟶ Z) [HasPullback (kernel.ι b) (kernel.ι c)]

/-- The actual kernel-inclusion pullback has its original common source inclusion. -/
def kernelPullbackι : pullback (kernel.ι b) (kernel.ι c) ⟶ X :=
  pullback.fst (kernel.ι b) (kernel.ι c) ≫ kernel.ι b

/-- Both actual pullback projections retain the same original source map. -/
theorem kernelPullbackι_snd : kernelPullbackι b c =
    pullback.snd (kernel.ι b) (kernel.ι c) ≫ kernel.ι c :=
  pullback.condition _ _

private theorem kernelPullbackι_first : kernelPullbackι b c ≫ b = 0 := by
  simp only [kernelPullbackι, Category.assoc, kernel.condition, comp_zero]

private theorem kernelPullbackι_second : kernelPullbackι b c ≫ c = 0 := by
  rw [kernelPullbackι_snd, Category.assoc, kernel.condition, comp_zero]

/-- The two original joint zero equations earn the actual kernel-inclusion pullback lift. -/
def jointKernelToPullback : jointKernel b c ⟶ pullback (kernel.ι b) (kernel.ι c) :=
  pullback.lift (kernel.lift b (jointKernelι b c) (jointKernelι_first b c))
    (kernel.lift c (jointKernelι b c) (jointKernelι_second b c)) (by
      rw [kernel.lift_ι, kernel.lift_ι])

/-- The first pullback component is the original kernel lift of the total joint inclusion. -/
@[reassoc (attr := simp)]
theorem jointKernelToPullback_fst :
    jointKernelToPullback b c ≫ pullback.fst (kernel.ι b) (kernel.ι c) =
      kernel.lift b (jointKernelι b c) (jointKernelι_first b c) := by
  simp only [jointKernelToPullback, pullback.lift_fst]

/-- The second pullback component is the independent original kernel lift. -/
@[reassoc (attr := simp)]
theorem jointKernelToPullback_snd :
    jointKernelToPullback b c ≫ pullback.snd (kernel.ι b) (kernel.ι c) =
      kernel.lift c (jointKernelι b c) (jointKernelι_second b c) := by
  simp only [jointKernelToPullback, pullback.lift_snd]

/-- The earned pullback map retains the actual common source inclusion. -/
@[reassoc (attr := simp)]
theorem jointKernelToPullback_ι :
    jointKernelToPullback b c ≫ kernelPullbackι b c = jointKernelι b c := by
  rw [kernelPullbackι, ← Category.assoc, jointKernelToPullback_fst, kernel.lift_ι]

/-- The actual common pullback inclusion earns its original joint-kernel lift. -/
def kernelPullbackToJoint : pullback (kernel.ι b) (kernel.ι c) ⟶ jointKernel b c := by
  exact jointKernelLift b c (kernelPullbackι b c)
    (kernelPullbackι_first b c) (kernelPullbackι_second b c)

/-- The reverse universal map retains that same original common source inclusion. -/
@[reassoc (attr := simp)]
theorem kernelPullbackToJoint_ι :
    kernelPullbackToJoint b c ≫ jointKernelι b c = kernelPullbackι b c :=
  jointKernelLift_ι _ _ _ _ _

/-- Original joint and pullback universal properties earn the actual meet-model Iso. -/
def jointKernelPullbackIso : jointKernel b c ≅ pullback (kernel.ι b) (kernel.ι c) where
  hom := jointKernelToPullback b c
  inv := kernelPullbackToJoint b c
  hom_inv_id := by
    apply jointKernel_hom_ext b c
    simp only [Category.assoc, kernelPullbackToJoint_ι, jointKernelToPullback_ι,
      Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (cancel_mono (kernel.ι b)).mp
      simp only [Category.assoc, jointKernelToPullback_fst_assoc, kernel.lift_ι,
        kernelPullbackToJoint_ι, Category.id_comp]
      rfl
    · apply (cancel_mono (kernel.ι c)).mp
      simp only [Category.assoc, jointKernelToPullback_snd_assoc, kernel.lift_ι,
        kernelPullbackToJoint_ι, Category.id_comp]
      exact kernelPullbackι_snd b c

end CategoryTheory.Limits.JointEquations
