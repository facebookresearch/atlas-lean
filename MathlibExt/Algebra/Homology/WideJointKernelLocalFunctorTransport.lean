/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelAssembly
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Local functor preservation of original heterogeneous kernel diagrams

A zero-preserving functor always gives the actual family-kernel comparison.
Its invertibility is earned when the original individual kernel diagrams and
their actual wide-pullback diagram are preserved. Product preservation is not
an input: the universal property is proved directly in the target family.

These local original diagrams are finite whenever the original index is finite.
Object, hom and index universes remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]

section Comparison

variable [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]

/-- Every zero-preserving functor gives the actual original joint-kernel comparison. -/
def wideJointKernelComparison :
    F.obj (wideJointKernel f K) ⟶ kernel (Pi.lift (fun i => F.map (f i))) :=
  kernel.lift _ (F.map (wideJointKernelι f K))
    (by
      apply (comp_familyProduct_zero_iff (fun i => F.map (f i)) _).mpr
      intro i
      rw [← F.map_comp, wideJointKernelι_component, F.map_zero])

/-- The actual family comparison retains the mapped original joint inclusion. -/
@[reassoc (attr := simp)]
theorem wideJointKernelComparison_ι :
    wideJointKernelComparison F f K ≫ kernel.ι (Pi.lift (fun i => F.map (f i))) =
      F.map (wideJointKernelι f K) := kernel.lift_ι _ _ _

end Comparison

/-- Preserved original individual kernels supply a lift through the mapped wide diagram. -/
def wideJointMappedKernelLift (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F)
    {T : D} (a : T ⟶ F.obj X) (ha : ∀ i, a ≫ F.map (f i) = 0) :
    T ⟶ F.obj (wideJointKernel f K) := by
  letI := hW
  let ai : ∀ i, T ⟶ F.obj (K i).pt := fun i => by
    letI := hF i
    exact (KernelFork.IsLimit.lift' (KernelFork.mapIsLimit (hK i) F) a (ha i)).1
  have wi : ∀ i, ai i ≫ F.map (K i).ι = a := by
    intro i
    letI := hF i
    exact (KernelFork.IsLimit.lift' (KernelFork.mapIsLimit (hK i) F) a (ha i)).2
  exact (isLimitOfPreserves F
    (limit.isLimit (WidePullbackShape.wideCospan X (fun i => (K i).pt)
      (fun i => (K i).ι)))).lift (WidePullbackShape.mkCone a ai wi)

/-- The preserved original wide diagram keeps the mapped lift's common-source coordinate. -/
@[reassoc (attr := simp)]
theorem wideJointMappedKernelLift_ι (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F)
    {T : D} (a : T ⟶ F.obj X) (ha : ∀ i, a ≫ F.map (f i) = 0) :
    wideJointMappedKernelLift F f K hK hF hW a ha ≫ F.map (wideJointKernelι f K) = a := by
  letI := hW
  exact (isLimitOfPreserves F
    (limit.isLimit (WidePullbackShape.wideCospan X (fun i => (K i).pt)
      (fun i => (K i).ι)))).fac _ none

/-- Actual preservation of the individual kernels makes the mapped base inclusion faithful. -/
theorem wideJointMappedKernel_hom_ext (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F)
    {T : D} (a b : T ⟶ F.obj (wideJointKernel f K))
    (h : a ≫ F.map (wideJointKernelι f K) = b ≫ F.map (wideJointKernelι f K)) :
    a = b := by
  letI := hW
  apply (isLimitOfPreserves F
    (limit.isLimit (WidePullbackShape.wideCospan X (fun i => (K i).pt)
      (fun i => (K i).ι)))).hom_ext
  rintro (_ | i)
  · exact h
  · letI := hF i
    letI := mono_of_isLimit_fork (KernelFork.mapIsLimit (hK i) F)
    apply (cancel_mono (F.map (K i).ι)).mp
    simpa only [Category.assoc, ← F.map_comp, WidePullback.π_arrow,
      wideJointKernelι] using h

section LocalIsomorphism

variable [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]

/-- The mapped original base is a native kernel fork for the mapped heterogeneous family. -/
def wideJointMappedKernelFork :
    KernelFork (Pi.lift (fun i => F.map (f i))) :=
  KernelFork.ofι (F.map (wideJointKernelι f K))
    (by
      apply (comp_familyProduct_zero_iff (fun i => F.map (f i)) _).mpr
      intro i
      rw [← F.map_comp, wideJointKernelι_component, F.map_zero])

/-- Local preservation of the individual kernels and original wide diagram earns
the target kernel. -/
def wideJointMappedKernelForkIsLimit (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F) :
    IsLimit (wideJointMappedKernelFork F f K) := by
  refine KernelFork.IsLimit.ofι _ _
    (fun a ha => wideJointMappedKernelLift F f K hK hF hW a
      ((comp_familyProduct_zero_iff (fun i => F.map (f i)) a).mp ha))
    (fun a ha => wideJointMappedKernelLift_ι F f K hK hF hW a
      ((comp_familyProduct_zero_iff (fun i => F.map (f i)) a).mp ha)) ?_
  intro T a ha m hm
  apply wideJointMappedKernel_hom_ext F f K hK hF hW
  rw [wideJointMappedKernelLift_ι, hm]

/-- The actual family comparison is an earned isomorphism from the preserved original diagrams. -/
def wideJointKernelLocalIso (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F) :
    F.obj (wideJointKernel f K) ≅ kernel (Pi.lift (fun i => F.map (f i))) :=
  (wideJointMappedKernelForkIsLimit F f K hK hF hW).conePointUniqueUpToIso
    (kernelIsKernel (Pi.lift (fun i => F.map (f i))))

/-- The earned local isomorphism uses the original native family comparison morphism. -/
theorem wideJointKernelLocalIso_hom (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F) :
    (wideJointKernelLocalIso F f K hK hF hW).hom = wideJointKernelComparison F f K := by
  apply (cancel_mono (kernel.ι (Pi.lift (fun i => F.map (f i))))).mp
  rw [wideJointKernelComparison_ι]
  exact (wideJointMappedKernelForkIsLimit F f K hK hF hW).conePointUniqueUpToIso_hom_comp
    (kernelIsKernel (Pi.lift (fun i => F.map (f i)))) WalkingParallelPair.zero

/-- Local preservation of the original finite diagrams proves invertibility
of the actual comparison. -/
theorem wideJointKernelComparison_isIso (hK : ∀ i, IsLimit (K i))
    (hF : ∀ i, PreservesLimit (parallelPair (f i) 0) F)
    (hW : PreservesLimit
      (WidePullbackShape.wideCospan X (fun i => (K i).pt) (fun i => (K i).ι)) F) :
    IsIso (wideJointKernelComparison F f K) := by
  rw [← wideJointKernelLocalIso_hom F f K hK hF hW]
  infer_instance

end LocalIsomorphism

end CategoryTheory.Limits.JointEquations

