/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointCokernelAssembly
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Original module wide quotients have actual indexed-range-sum charts

The native joint wide quotient is the original target module modulo the
supremum of all original images. Original image vanishing and quotient
universality earn both chart maps. Arbitrary rings and independent index and
carrier worlds are retained; no quotient outcome is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uR vM

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {R : Type uR} [Ring R]
  {X : ModuleCat.{vM} R} {Y : I → ModuleCat.{vM} R}
  (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]

/-- The original image supremum has its actual target-quotient projection. -/
def wideJointModuleRangeProjection : X ⟶ ModuleCat.of R (X ⧸ ⨆ i, (f i).hom.range) :=
  ModuleCat.ofHom (⨆ i, (f i).hom.range).mkQ

/-- Every original image is killed by the actual indexed-range-sum projection. -/
@[reassoc (attr := simp)]
theorem wideJointModuleRangeProjection_component (i : I) :
    f i ≫ wideJointModuleRangeProjection f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  exact (le_iSup (fun i => (f i).hom.range) i) ⟨x, rfl⟩

/-- The actual original wide projection kills the entire indexed supremum of images. -/
theorem wideJointModuleRange_le_kernel :
    (⨆ i, (f i).hom.range) ≤ (wideJointCokernelπ f Q).hom.ker := by
  refine iSup_le (fun i => ?_)
  rintro x ⟨y, rfl⟩
  exact congrArg (fun m => m y) (wideJointCokernel_component_π f Q i)

/-- The original image-supremum quotient descends to the actual native joint point. -/
def wideJointModuleRangeLift :
    ModuleCat.of R (X ⧸ ⨆ i, (f i).hom.range) ⟶ wideJointCokernel f Q :=
  ModuleCat.ofHom ((⨆ i, (f i).hom.range).liftQ (wideJointCokernelπ f Q).hom
    (by exact wideJointModuleRange_le_kernel f Q))

/-- The original quotient lift retains its actual native head-projection value. -/
@[reassoc (attr := simp)]
theorem wideJointModuleRangeProjection_lift :
    wideJointModuleRangeProjection f ≫ wideJointModuleRangeLift f Q =
      wideJointCokernelπ f Q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Actual individual quotient universality earns the original image-supremum chart. -/
def wideJointModuleCokernelIso (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernel f Q ≅ ModuleCat.of R (X ⧸ ⨆ i, (f i).hom.range) where
  hom := wideJointCokernelDesc f Q hQ (wideJointModuleRangeProjection f)
    (fun i => wideJointModuleRangeProjection_component f i)
  inv := wideJointModuleRangeLift f Q
  hom_inv_id := by
    letI := wideJointCokernelπ_epi f Q hQ
    apply (cancel_epi (wideJointCokernelπ f Q)).mp
    rw [← Category.assoc, wideJointCokernelπ_desc,
      wideJointModuleRangeProjection_lift, Category.comp_id]
  inv_hom_id := by
    letI : Epi (wideJointModuleRangeProjection f) :=
      (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    apply (cancel_epi (wideJointModuleRangeProjection f)).mp
    rw [← Category.assoc, wideJointModuleRangeProjection_lift,
      wideJointCokernelπ_desc, Category.comp_id]

/-- The actual original wide class reads as its indexed-image quotient representative. -/
@[reassoc (attr := simp)]
theorem wideJointModuleCokernelπ_iso_hom (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelπ f Q ≫ (wideJointModuleCokernelIso f Q hQ).hom =
      wideJointModuleRangeProjection f := wideJointCokernelπ_desc _ _ _ _ _

/-- The inverse original quotient chart retains the actual native head projection. -/
@[reassoc (attr := simp)]
theorem wideJointModuleRangeProjection_iso_inv (hQ : ∀ i, IsColimit (Q i)) :
    wideJointModuleRangeProjection f ≫ (wideJointModuleCokernelIso f Q hQ).inv =
      wideJointCokernelπ f Q := wideJointModuleRangeProjection_lift _ _

end CategoryTheory.Limits.JointEquations

