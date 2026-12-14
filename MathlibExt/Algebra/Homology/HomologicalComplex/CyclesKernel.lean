/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Cycles preserve the actual kernel of a complex map

Evaluation preserves kernels. A cycle annihilated by a complex map therefore
lifts to its degreewise kernel, and the monic kernel inclusion proves that
the lift is still a cycle. This constructs the kernel universal property
after taking cycles, for every complex shape and degree.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (f : K ⟶ L) (i : ι)

private def evalKernelIsKernel :
    IsLimit ((KernelFork.ofι (kernel.ι f) (kernel.condition f)).map (eval C c i)) :=
  KernelFork.mapIsLimit _ (kernelIsKernel f) (eval C c i)

private def kernelPointLift {X : C} (g : X ⟶ K.cycles i)
    (hg : g ≫ cyclesMap f i = 0) : X ⟶ (kernel f).X i :=
  (KernelFork.IsLimit.lift' (evalKernelIsKernel f i) (g ≫ K.iCycles i) (by
    change (g ≫ K.iCycles i) ≫ f.f i = 0
    rw [Category.assoc, ← cyclesMap_i f i, ← Category.assoc, hg, zero_comp])).1

private theorem kernelPointLift_ι {X : C} (g : X ⟶ K.cycles i)
    (hg : g ≫ cyclesMap f i = 0) :
    kernelPointLift f i g hg ≫ (kernel.ι f).f i = g ≫ K.iCycles i :=
  (KernelFork.IsLimit.lift' (evalKernelIsKernel f i) (g ≫ K.iCycles i) (by
    change (g ≫ K.iCycles i) ≫ f.f i = 0
    rw [Category.assoc, ← cyclesMap_i f i, ← Category.assoc, hg, zero_comp])).2

private theorem kernelPointLift_d {X : C} (g : X ⟶ K.cycles i)
    (hg : g ≫ cyclesMap f i = 0) :
    kernelPointLift f i g hg ≫ (kernel f).d i (c.next i) = 0 := by
  letI : Mono ((kernel.ι f).f (c.next i)) :=
    Fork.IsLimit.mono (evalKernelIsKernel f (c.next i))
  apply (cancel_mono ((kernel.ι f).f (c.next i))).mp
  rw [Category.assoc, ← (kernel.ι f).comm i (c.next i), ← Category.assoc,
    kernelPointLift_ι, Category.assoc, K.iCycles_d, comp_zero, zero_comp]

private def kernelCyclesLift {X : C} (g : X ⟶ K.cycles i)
    (hg : g ≫ cyclesMap f i = 0) : X ⟶ (kernel f).cycles i :=
  (kernel f).liftCycles (kernelPointLift f i g hg) (c.next i) rfl
    (kernelPointLift_d f i g hg)

private theorem kernelCyclesLift_comp {X : C} (g : X ⟶ K.cycles i)
    (hg : g ≫ cyclesMap f i = 0) :
    kernelCyclesLift f i g hg ≫ cyclesMap (kernel.ι f) i = g := by
  apply (cancel_mono (K.iCycles i)).mp
  rw [Category.assoc, cyclesMap_i, ← Category.assoc]
  change ((kernel f).liftCycles (kernelPointLift f i g hg) (c.next i) rfl
      (kernelPointLift_d f i g hg) ≫ (kernel f).iCycles i) ≫ (kernel.ι f).f i =
    g ≫ K.iCycles i
  rw [liftCycles_i, kernelPointLift_ι]

/-- The cycles of the actual kernel are the kernel of the actual cycles map. -/
def cyclesKernelIsKernel :
    IsLimit (KernelFork.ofι (f := cyclesMap f i) (cyclesMap (kernel.ι f) i) (by
      rw [← cyclesMap_comp, kernel.condition, cyclesMap_zero])) := by
  refine KernelFork.IsLimit.ofι _ _
    (fun g hg => kernelCyclesLift f i g hg)
    (fun g hg => kernelCyclesLift_comp f i g hg) ?_
  intro X g hg m hm
  letI : Mono ((kernel.ι f).f i) :=
    Fork.IsLimit.mono (evalKernelIsKernel f i)
  apply (cancel_mono ((kernel f).iCycles i)).mp
  apply (cancel_mono ((kernel.ι f).f i)).mp
  calc
    _ = (m ≫ cyclesMap (kernel.ι f) i) ≫ K.iCycles i := by
      simp only [Category.assoc]
      rw [cyclesMap_i]
    _ = g ≫ K.iCycles i := by rw [hm]
    _ = (kernelCyclesLift f i g hg ≫ (kernel f).iCycles i) ≫ (kernel.ι f).f i := by
      simpa only [Category.assoc, cyclesMap_i] using
        (congrArg (fun z => z ≫ K.iCycles i) (kernelCyclesLift_comp f i g hg)).symm

/-- The native cycles functor preserves the kernel of every complex map. -/
theorem cyclesFunctor_preservesKernel :
    PreservesLimit (parallelPair f 0) (cyclesFunctor C c i) := by
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  exact (KernelFork.isLimitMapConeEquiv
    (KernelFork.ofι (kernel.ι f) (kernel.condition f)) (cyclesFunctor C c i)).symm
      (cyclesKernelIsKernel f i)

/-- The native kernel comparison, with its preservation proof earned from
the original cycle and kernel universal properties. -/
def cyclesKernelIso : (kernel f).cycles i ≅ kernel (cyclesMap f i) := by
  letI := cyclesFunctor_preservesKernel f i
  exact PreservesKernel.iso (cyclesFunctor C c i) f

/-- The comparison retains the actual cycles map of the kernel inclusion. -/
@[reassoc]
theorem cyclesKernelIso_hom_ι :
    (cyclesKernelIso f i).hom ≫ kernel.ι (cyclesMap f i) =
      cyclesMap (kernel.ι f) i := by
  letI := cyclesFunctor_preservesKernel f i
  change (PreservesKernel.iso (cyclesFunctor C c i) f).hom ≫
      kernel.ι (cyclesMap f i) = cyclesMap (kernel.ι f) i
  simpa only [PreservesKernel.iso_hom, cyclesFunctor] using
    kernelComparison_comp_ι f (cyclesFunctor C c i)

end HomologicalComplex
