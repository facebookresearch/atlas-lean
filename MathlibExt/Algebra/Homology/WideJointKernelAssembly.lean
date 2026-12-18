/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Original heterogeneous kernels assemble by native wide pullbacks

For an indexed family of maps with common source, retain an actual kernel fork
for each map. A native wide pullback of their original inclusions is the joint
kernel. Its universal property is earned before any chosen product kernel is
identified. The index, object and hom universes are independent.

Only the indicated original limits and product are used. In finite applications
these are finite diagrams; no arbitrary product preservation is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))

variable [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]

/-- The native wide pullback retains the original individual kernel points. -/
abbrev wideJointKernel : C :=
  widePullback X (fun i => (K i).pt) (fun i => (K i).ι)

/-- The original joint-kernel inclusion is the native wide-pullback base map. -/
abbrev wideJointKernelι : wideJointKernel f K ⟶ X :=
  WidePullback.base (fun i => (K i).ι)

/-- The joint inclusion kills every original heterogeneous equation. -/
@[reassoc (attr := simp)]
theorem wideJointKernelι_component (i : I) : wideJointKernelι f K ≫ f i = 0 := by
  rw [wideJointKernelι, ← WidePullback.π_arrow (fun i => (K i).ι) i,
    Category.assoc, (K i).condition, comp_zero]

/-- Original individual kernel universality supplies the actual joint lift. -/
def wideJointKernelLift (hK : ∀ i, IsLimit (K i)) {T : C} (a : T ⟶ X)
    (ha : ∀ i, a ≫ f i = 0) : T ⟶ wideJointKernel f K :=
  WidePullback.lift (arrows := fun i => (K i).ι) a
    (fun i => (KernelFork.IsLimit.lift' (hK i) a (ha i)).1)
    (by intro i; exact (KernelFork.IsLimit.lift' (hK i) a (ha i)).2)

/-- The joint lift keeps the original source coordinate. -/
@[reassoc (attr := simp)]
theorem wideJointKernelLift_ι (hK : ∀ i, IsLimit (K i)) {T : C} (a : T ⟶ X)
    (ha : ∀ i, a ≫ f i = 0) : wideJointKernelLift f K hK a ha ≫ wideJointKernelι f K = a := by
  simp only [wideJointKernelLift, wideJointKernelι, WidePullback.lift_base]

/-- Every native wide-pullback coordinate is the actual original kernel lift. -/
@[reassoc (attr := simp)]
theorem wideJointKernelLift_π (hK : ∀ i, IsLimit (K i)) {T : C} (a : T ⟶ X)
    (ha : ∀ i, a ≫ f i = 0) (i : I) :
    wideJointKernelLift f K hK a ha ≫ WidePullback.π (fun i => (K i).ι) i =
      (KernelFork.IsLimit.lift' (hK i) a (ha i)).1 := by
  simp only [wideJointKernelLift, WidePullback.lift_π]

/-- The original base coordinate detects maps into the actual joint kernel. -/
theorem wideJointKernel_hom_ext (hK : ∀ i, IsLimit (K i)) {T : C}
    (a b : T ⟶ wideJointKernel f K)
    (h : a ≫ wideJointKernelι f K = b ≫ wideJointKernelι f K) : a = b := by
  apply WidePullback.hom_ext (fun i => (K i).ι) a b ?_ h
  intro i
  letI := mono_of_isLimit_fork (hK i)
  apply (cancel_mono (K i).ι).mp
  simpa only [Category.assoc, WidePullback.π_arrow] using h

/-- Actual individual kernel limits earn monicity of the joint inclusion. -/
theorem wideJointKernelι_mono (hK : ∀ i, IsLimit (K i)) : Mono (wideJointKernelι f K) where
  right_cancellation a b h := wideJointKernel_hom_ext f K hK a b h

/-- Every original joint lift is unique through the native base inclusion. -/
theorem wideJointKernelLift_unique (hK : ∀ i, IsLimit (K i)) {T : C}
    (a : T ⟶ X) (ha : ∀ i, a ≫ f i = 0) (m : T ⟶ wideJointKernel f K)
    (hm : m ≫ wideJointKernelι f K = a) : m = wideJointKernelLift f K hK a ha := by
  apply wideJointKernel_hom_ext f K hK
  rw [wideJointKernelLift_ι, hm]

section Product

variable [HasProduct Y]

/-- Vanishing against the original product lift is exactly componentwise vanishing. -/
theorem comp_familyProduct_zero_iff {T : C} (a : T ⟶ X) :
    a ≫ Pi.lift f = 0 ↔ ∀ i, a ≫ f i = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun g => g ≫ Pi.π Y i) h
    simpa only [Category.assoc, Pi.lift_comp_π, zero_comp] using hi
  · intro h
    apply Pi.hom_ext
    intro i
    simpa only [Category.assoc, Pi.lift_comp_π, zero_comp] using h i

/-- The original wide-pullback base gives a kernel fork for the actual product lift. -/
def wideJointKernelFork : KernelFork (Pi.lift f) :=
  KernelFork.ofι (wideJointKernelι f K)
    ((comp_familyProduct_zero_iff f _).mpr (wideJointKernelι_component f K))

/-- Original individual kernels and the actual wide pullback earn the joint kernel property. -/
def wideJointKernelForkIsLimit (hK : ∀ i, IsLimit (K i)) :
    IsLimit (wideJointKernelFork f K) := by
  refine KernelFork.IsLimit.ofι _ _
    (fun a ha => wideJointKernelLift f K hK a ((comp_familyProduct_zero_iff f a).mp ha))
    (fun a ha => wideJointKernelLift_ι f K hK a ((comp_familyProduct_zero_iff f a).mp ha)) ?_
  intro T a ha m hm
  exact wideJointKernelLift_unique f K hK a ((comp_familyProduct_zero_iff f a).mp ha) m hm

variable [HasKernel (Pi.lift f)]

/-- The original joint wide-pullback point identifies with the actual chosen product kernel. -/
def wideJointKernelProductIso (hK : ∀ i, IsLimit (K i)) :
    wideJointKernel f K ≅ kernel (Pi.lift f) :=
  (wideJointKernelForkIsLimit f K hK).conePointUniqueUpToIso (kernelIsKernel (Pi.lift f))

/-- The earned product-kernel isomorphism preserves the original joint inclusion. -/
@[reassoc (attr := simp)]
theorem wideJointKernelProductIso_hom_ι (hK : ∀ i, IsLimit (K i)) :
    (wideJointKernelProductIso f K hK).hom ≫ kernel.ι (Pi.lift f) = wideJointKernelι f K :=
  (wideJointKernelForkIsLimit f K hK).conePointUniqueUpToIso_hom_comp
    (kernelIsKernel (Pi.lift f)) WalkingParallelPair.zero

/-- The inverse chosen-kernel comparison retains the original native inclusion. -/
@[reassoc (attr := simp)]
theorem wideJointKernelProductIso_inv_ι (hK : ∀ i, IsLimit (K i)) :
    (wideJointKernelProductIso f K hK).inv ≫ wideJointKernelι f K = kernel.ι (Pi.lift f) :=
  (wideJointKernelForkIsLimit f K hK).conePointUniqueUpToIso_inv_comp
    (kernelIsKernel (Pi.lift f)) WalkingParallelPair.zero

end Product

end CategoryTheory.Limits.JointEquations

