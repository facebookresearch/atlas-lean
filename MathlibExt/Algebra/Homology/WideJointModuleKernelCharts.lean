/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelAssembly
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Original module wide kernels have actual indexed-intersection charts

For an arbitrary ring and heterogeneous module targets, the actual joint wide
kernel is the original intersection of the individual linear kernels. Native
original lifts earn both directions of the chart. The ring, index and carrier
worlds remain independent, and no product-model chart is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uR vM

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {R : Type uR} [Ring R]
  {X : ModuleCat.{vM} R} {Y : I → ModuleCat.{vM} R}
  (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]

/-- The original indexed intersection has its actual module subtype inclusion. -/
def wideJointModuleKernelSubtype : ModuleCat.of R (⨅ i, (f i).hom.ker) ⟶ X :=
  ModuleCat.ofHom (⨅ i, (f i).hom.ker).subtype

/-- The original intersection subtype kills every heterogeneous module equation. -/
@[reassoc (attr := simp)]
theorem wideJointModuleKernelSubtype_component (i : I) :
    wideJointModuleKernelSubtype f ≫ f i = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Submodule.mem_iInf (fun i => (f i).hom.ker)).mp x.property i

/-- The actual wide inclusion reads into the original indexed kernel intersection. -/
def wideJointModuleKernelReadout :
    wideJointKernel f K ⟶ ModuleCat.of R (⨅ i, (f i).hom.ker) :=
  ModuleCat.ofHom (LinearMap.codRestrict (⨅ i, (f i).hom.ker) (wideJointKernelι f K).hom
    (by
      intro x
      apply (Submodule.mem_iInf (fun i => (f i).hom.ker)).mpr
      intro i
      exact congrArg (fun m => m x) (wideJointKernelι_component f K i)))

/-- The actual intersection reader retains the original common-source coordinate. -/
@[reassoc (attr := simp)]
theorem wideJointModuleKernelReadout_subtype :
    wideJointModuleKernelReadout f K ≫ wideJointModuleKernelSubtype f = wideJointKernelι f K := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Original individual kernel universality earns the native indexed-intersection chart. -/
def wideJointModuleKernelIso (hK : ∀ i, IsLimit (K i)) :
    wideJointKernel f K ≅ ModuleCat.of R (⨅ i, (f i).hom.ker) where
  hom := wideJointModuleKernelReadout f K
  inv := wideJointKernelLift f K hK (wideJointModuleKernelSubtype f)
    (fun i => wideJointModuleKernelSubtype_component f i)
  hom_inv_id := by
    apply wideJointKernel_hom_ext f K hK
    rw [Category.assoc, wideJointKernelLift_ι, wideJointModuleKernelReadout_subtype,
      Category.id_comp]
  inv_hom_id := by
    letI : Mono (wideJointModuleKernelSubtype f) :=
      (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    apply (cancel_mono (wideJointModuleKernelSubtype f)).mp
    rw [Category.assoc, wideJointModuleKernelReadout_subtype, wideJointKernelLift_ι,
      Category.id_comp]

/-- The earned module chart embeds each original intersection element into the native wide point. -/
@[reassoc (attr := simp)]
theorem wideJointModuleKernelIso_inv_ι (hK : ∀ i, IsLimit (K i)) :
    (wideJointModuleKernelIso f K hK).inv ≫ wideJointKernelι f K =
      wideJointModuleKernelSubtype f := wideJointKernelLift_ι _ _ _ _ _

/-- The original native wide element retains its literal indexed-intersection readout. -/
@[reassoc (attr := simp)]
theorem wideJointModuleKernelIso_hom_subtype (hK : ∀ i, IsLimit (K i)) :
    (wideJointModuleKernelIso f K hK).hom ≫ wideJointModuleKernelSubtype f =
      wideJointKernelι f K := wideJointModuleKernelReadout_subtype _ _

/-- Reading an actual native wide element retains the original module value. -/
theorem wideJointModuleKernelIso_value (hK : ∀ i, IsLimit (K i))
    (x : wideJointKernel f K) :
    ((wideJointModuleKernelIso f K hK).hom x).val = wideJointKernelι f K x := rfl

end CategoryTheory.Limits.JointEquations

