/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelLocalFunctorTransport
public import MathlibExt.Algebra.Homology.WideJointCokernelLocalFunctorTransport
public import Mathlib.Algebra.Homology.ShortComplex.Basic

/-!
# Actual finite-family comparison rows use the original native maps

A zero-preserving functor maps the original joint inclusion or projection.
The mapped heterogeneous equations give the other map of an actual native
short complex. Its native kernel lift or cokernel descent is exactly the
already-defined family comparison, with no expected comparison or exactness
argument. Category, hom and index worlds remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]

/-- The original mapped inclusion and actual target-family product lift form a native short
complex. -/
def wideKernelComparisonRow : ShortComplex D :=
  ShortComplex.mk (F.map (wideJointKernelι f K)) (Pi.lift (fun i => F.map (f i)))
    (by
      apply (comp_familyProduct_zero_iff (fun i => F.map (f i)) _).mpr
      intro i
      rw [← F.map_comp, wideJointKernelι_component, F.map_zero])

/-- The actual family comparison row retains its original mapped joint inclusion. -/
theorem wideKernelComparisonRow_f :
    (wideKernelComparisonRow F f K).f = F.map (wideJointKernelι f K) := rfl

/-- The actual comparison row retains every original heterogeneous target equation. -/
theorem wideKernelComparisonRow_g :
    (wideKernelComparisonRow F f K).g = Pi.lift (fun i => F.map (f i)) := rfl

variable [HasKernel (Pi.lift (fun i => F.map (f i)))]

/-- The native short-complex kernel lift is the actual original family comparison map. -/
theorem wideKernelComparisonRow_kernelLift :
    kernel.lift (wideKernelComparisonRow F f K).g
      (wideKernelComparisonRow F f K).f (wideKernelComparisonRow F f K).zero =
        wideJointKernelComparison F f K := rfl

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]

/-- The actual target-family image sum and original mapped projection form a native short
complex. -/
def wideCokernelComparisonRow : ShortComplex D :=
  ShortComplex.mk (Sigma.desc (fun i => F.map (f i))) (F.map (wideJointCokernelπ f Q))
    (by
      apply (familyCoproduct_comp_zero_iff (fun i => F.map (f i)) _).mpr
      intro i
      rw [← F.map_comp, wideJointCokernel_component_π, F.map_zero])

/-- The actual quotient comparison row retains every mapped original image equation. -/
theorem wideCokernelComparisonRow_f :
    (wideCokernelComparisonRow F f Q).f = Sigma.desc (fun i => F.map (f i)) := rfl

/-- The actual quotient row retains its original mapped common-target projection. -/
theorem wideCokernelComparisonRow_g :
    (wideCokernelComparisonRow F f Q).g = F.map (wideJointCokernelπ f Q) := rfl

variable [HasCokernel (Sigma.desc (fun i => F.map (f i)))]

/-- The native short-complex cokernel descent is the actual original family comparison. -/
theorem wideCokernelComparisonRow_cokernelDesc :
    cokernel.desc (wideCokernelComparisonRow F f Q).f
      (wideCokernelComparisonRow F f Q).g (wideCokernelComparisonRow F f Q).zero =
        wideJointCokernelComparison F f Q := rfl

end Cokernel

end CategoryTheory.Limits.JointEquations

