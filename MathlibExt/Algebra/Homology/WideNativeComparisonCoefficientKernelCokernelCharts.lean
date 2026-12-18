/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import MathlibExt.Algebra.Homology.WideFamilyCoefficientCancellation

/-!
# Native kernel and cokernel maps identify original finite comparison charts

The actual comparison square has a native monic kernel inclusion or epic
quotient projection. Native kernel.map and cokernel.map therefore give
isomorphisms of the actual comparison kernels or cokernels with those of
the original mapped inclusion or projection.

The same cancellation applies to original compatible coefficient maps.
Every chart is the canonical native map; no parallel chart factory or
expected isomorphism argument is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  {X : C} {Y : I → C}

section KernelComparison

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]
  [HasKernel (Pi.lift (fun i => F.map (f i)))]
  [HasKernel (wideJointKernelComparison F f K)]
  [HasKernel (F.map (wideJointKernelι f K))]

/-- The canonical native kernel map identifies the actual comparison kernel with mapped-inclusion
kernel. -/
theorem wideKernelComparison_nativeKernelMap_isIso :
    IsIso (kernel.map (wideJointKernelComparison F f K) (F.map (wideJointKernelι f K))
      (𝟙 _) (kernel.ι (Pi.lift (fun i => F.map (f i))))
      (by rw [wideJointKernelComparison_ι, Category.id_comp])) := by
  infer_instance

/-- The actual chosen comparison-kernel chart retains the original native inclusion. -/
theorem wideKernelComparison_nativeKernelMap_ι :
    kernel.map (wideJointKernelComparison F f K) (F.map (wideJointKernelι f K))
      (𝟙 _) (kernel.ι (Pi.lift (fun i => F.map (f i))))
      (by rw [wideJointKernelComparison_ι, Category.id_comp]) ≫
        kernel.ι (F.map (wideJointKernelι f K)) = kernel.ι (wideJointKernelComparison F f K) := by
  simp only [kernel.map, kernel.lift_ι, Category.comp_id]

end KernelComparison

section CokernelComparison

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (wideJointCokernelComparison F f Q)]
  [HasCokernel (F.map (wideJointCokernelπ f Q))]

/-- The native cokernel map identifies the original mapped-projection and actual comparison
cokernels. -/
theorem wideCokernelComparison_nativeCokernelMap_isIso :
    IsIso (cokernel.map (F.map (wideJointCokernelπ f Q)) (wideJointCokernelComparison F f Q)
      (cokernel.π (Sigma.desc (fun i => F.map (f i)))) (𝟙 _)
      (by rw [Category.comp_id, wideJointCokernelπ_comparison])) := by
  infer_instance

/-- The actual native comparison-cokernel chart retains its original quotient projection. -/
theorem wideCokernelComparison_nativeCokernelMap_π :
    cokernel.π (F.map (wideJointCokernelπ f Q)) ≫
      cokernel.map (F.map (wideJointCokernelπ f Q)) (wideJointCokernelComparison F f Q)
        (cokernel.π (Sigma.desc (fun i => F.map (f i)))) (𝟙 _)
        (by rw [Category.comp_id, wideJointCokernelπ_comparison]) =
          cokernel.π (wideJointCokernelComparison F f Q) := by
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp]

end CokernelComparison

section KernelCoefficient

variable {X' : C} {Y' : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]

/-- Native original coefficient kernels identify through the actual monic target wide inclusion. -/
theorem wideKernelCoefficient_nativeKernelMap_isIso (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i)
    [HasKernel (wideJointKernelMap f K g L hL p q w)]
    [HasKernel (wideJointKernelι f K ≫ p)] :
    IsIso (kernel.map (wideJointKernelMap f K g L hL p q w) (wideJointKernelι f K ≫ p)
      (𝟙 _) (wideJointKernelι g L)
      (by rw [wideJointKernelMap_ι, Category.id_comp])) := by
  letI := wideJointKernelι_mono g L hL
  infer_instance

end KernelCoefficient

section CokernelCoefficient

variable {X' : C} {Y' : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]

/-- Native original coefficient cokernels identify through the actual epic source wide
projection. -/
theorem wideCokernelCoefficient_nativeCokernelMap_isIso (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i)
    [HasCokernel (wideJointCokernelMap f Q g S hQ p q w)]
    [HasCokernel (q ≫ wideJointCokernelπ g S)] :
    IsIso (cokernel.map (q ≫ wideJointCokernelπ g S) (wideJointCokernelMap f Q g S hQ p q w)
      (wideJointCokernelπ f Q) (𝟙 _)
      (by rw [Category.comp_id, wideJointCokernelπ_map])) := by
  letI := wideJointCokernelπ_epi f Q hQ
  infer_instance

end CokernelCoefficient

end CategoryTheory.Limits.JointEquations

