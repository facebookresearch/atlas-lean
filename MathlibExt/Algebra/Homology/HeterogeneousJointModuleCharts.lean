/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientMaps
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original module intersection and range-sum charts for heterogeneous maps

The actual native joint kernel is read as the intersection of the two
original linear kernels, even when their targets differ. Dually, two
independent image sources give the quotient by their original range sum.
The charts follow from the original inclusion/projection and universal
properties; no module model or comparison isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vM

namespace CategoryTheory.Limits.JointEquations

variable {R : Type uR} [Ring R] {X Y Z : ModuleCat.{vM} R}

/-- The original kernel intersection is included in its actual common source module. -/
def jointModuleSubtype (b : X ⟶ Y) (c : X ⟶ Z) :
    ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) ⟶ X :=
  ModuleCat.ofHom (b.hom.ker ⊓ c.hom.ker).subtype

private theorem jointModuleSubtype_first (b : X ⟶ Y) (c : X ⟶ Z) :
    jointModuleSubtype b c ≫ b = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.1

private theorem jointModuleSubtype_second (b : X ⟶ Y) (c : X ⟶ Z) :
    jointModuleSubtype b c ≫ c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property.2

/-- Each actual joint-kernel element has its original value in both linear kernels. -/
def jointModuleKernelReadout (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernel b c ⟶ ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) :=
  ModuleCat.ofHom ((jointKernelι b c).hom.codRestrict (b.hom.ker ⊓ c.hom.ker)
    (fun x => ⟨
      congrArg (fun f : jointKernel b c ⟶ Y => f x) (jointKernelι_first b c),
      congrArg (fun f : jointKernel b c ⟶ Z => f x) (jointKernelι_second b c)⟩))

/-- The heterogeneous common-kernel chart retains the actual original inclusion. -/
@[reassoc (attr := simp)]
theorem jointModuleKernelReadout_subtype (b : X ⟶ Y) (c : X ⟶ Z) :
    jointModuleKernelReadout b c ≫ jointModuleSubtype b c = jointKernelι b c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Native joint universality earns the original heterogeneous intersection isomorphism. -/
def jointModuleKernelIso (b : X ⟶ Y) (c : X ⟶ Z) :
    jointKernel b c ≅ ModuleCat.of R (b.hom.ker ⊓ c.hom.ker) where
  hom := jointModuleKernelReadout b c
  inv := by
    exact jointKernelLift b c (jointModuleSubtype b c)
      (jointModuleSubtype_first b c) (jointModuleSubtype_second b c)
  hom_inv_id := by
    apply jointKernel_hom_ext b c
    rw [Category.assoc, jointKernelLift_ι, jointModuleKernelReadout_subtype,
      Category.id_comp]
  inv_hom_id := by
    letI : Mono (jointModuleSubtype b c) :=
      (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    apply (cancel_mono (jointModuleSubtype b c)).mp
    rw [Category.assoc, jointModuleKernelReadout_subtype, jointKernelLift_ι,
      Category.id_comp]

/-- The inverse actual module chart gives the original value after total inclusion. -/
@[reassoc (attr := simp)]
theorem jointModuleKernelIso_inv_ι (b : X ⟶ Y) (c : X ⟶ Z) :
    (jointModuleKernelIso b c).inv ≫ jointKernelι b c = jointModuleSubtype b c :=
  jointKernelLift_ι _ _ _ _ _

/-- The original range-sum projection retains two independent image sources. -/
def jointModuleRangeProjection (b : Y ⟶ X) (c : Z ⟶ X) :
    X ⟶ ModuleCat.of R (X ⧸ (b.hom.range ⊔ c.hom.range)) :=
  ModuleCat.ofHom (b.hom.range ⊔ c.hom.range).mkQ

private theorem first_jointModuleRangeProjection (b : Y ⟶ X) (c : Z ⟶ X) :
    b ≫ jointModuleRangeProjection b c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_left (show b x ∈ b.hom.range from ⟨x, rfl⟩)

private theorem second_jointModuleRangeProjection (b : Y ⟶ X) (c : Z ⟶ X) :
    c ≫ jointModuleRangeProjection b c = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact le_sup_right (show c x ∈ c.hom.range from ⟨x, rfl⟩)

private theorem jointModuleRange_projection_kernel (b : Y ⟶ X) (c : Z ⟶ X) :
    b.hom.range ⊔ c.hom.range ≤ (jointCokernelπ b c).hom.ker := by
  apply sup_le
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun f : Y ⟶ jointCokernel b c => f y) (first_jointCokernelπ b c)
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun f : Z ⟶ jointCokernel b c => f y) (second_jointCokernelπ b c)

/-- The original joint projection descends through the actual quotient by the range sum. -/
def jointModuleRangeLift (b : Y ⟶ X) (c : Z ⟶ X) :
    ModuleCat.of R (X ⧸ (b.hom.range ⊔ c.hom.range)) ⟶ jointCokernel b c := by
  exact ModuleCat.ofHom ((b.hom.range ⊔ c.hom.range).liftQ (jointCokernelπ b c).hom
    (jointModuleRange_projection_kernel b c))

/-- The quotient-by-sum lift has its original total-projection readout. -/
@[reassoc (attr := simp)]
theorem jointModuleRangeProjection_lift (b : Y ⟶ X) (c : Z ⟶ X) :
    jointModuleRangeProjection b c ≫ jointModuleRangeLift b c = jointCokernelπ b c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Native joint cokernel universality earns the original quotient-by-range-sum isomorphism. -/
def jointModuleCokernelIso (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernel b c ≅ ModuleCat.of R (X ⧸ (b.hom.range ⊔ c.hom.range)) where
  hom := by
    exact jointCokernelDesc b c (jointModuleRangeProjection b c)
      (first_jointModuleRangeProjection b c) (second_jointModuleRangeProjection b c)
  inv := jointModuleRangeLift b c
  hom_inv_id := by
    apply jointCokernel_hom_ext b c
    rw [← Category.assoc, jointCokernelπ_desc, jointModuleRangeProjection_lift,
      Category.comp_id]
  inv_hom_id := by
    letI : Epi (jointModuleRangeProjection b c) :=
      (ModuleCat.epi_iff_surjective _).mpr (b.hom.range ⊔ c.hom.range).mkQ_surjective
    apply (cancel_epi (jointModuleRangeProjection b c)).mp
    rw [← Category.assoc, jointModuleRangeProjection_lift, jointCokernelπ_desc,
      Category.comp_id]

/-- The earned joint quotient chart retains the literal original common-target projection. -/
@[reassoc (attr := simp)]
theorem jointModuleCokernelIso_π_hom (b : Y ⟶ X) (c : Z ⟶ X) :
    jointCokernelπ b c ≫ (jointModuleCokernelIso b c).hom =
      jointModuleRangeProjection b c := jointCokernelπ_desc _ _ _ _ _

end CategoryTheory.Limits.JointEquations
