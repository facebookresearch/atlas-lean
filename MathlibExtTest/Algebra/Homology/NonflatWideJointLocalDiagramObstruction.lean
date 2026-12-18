/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelLocalFunctorTransport
public import MathlibExt.Algebra.Homology.WideJointModuleKernelCharts
public import MathlibExtTest.Algebra.Homology.NonflatHeterogeneousJointCoefficient
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# An actual nonflat tensor misses a finite heterogeneous wide-kernel class

Reuse the original integer scalar-two equation, rank-two zero equation and
tensor-right ZMod8 functor. Add an original zero third equation. The source
wide kernel is zero by original scalar-two injectivity, while the actual
target product kernel contains the nonzero original tensor1⊗4.

The resulting comparison is not epic. Consequently the actual tensor cannot
preserve all original individual kernel diagrams and their wide diagram.
This is an earned obstruction to the local preservation assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatWideJoint

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.JointEquations
open MathlibExtTest.NonflatHeterogeneousJointCoefficient

/-- The original finite index retains two existing equations and one zero equation. -/
abbrev Index := Bool ⊕ Unit

/-- The actual target family retains the original integer and rank-two module carriers. -/
def targets : Index → ModuleCat.{0} ℤ
  | .inl false => Z
  | .inl true => T
  | .inr _ => Z

/-- The original equations keep scalar-two, rank-two zero and the added zero map. -/
def equations : (i : Index) → Z ⟶ targets i
  | .inl false => b
  | .inl true => c
  | .inr _ => 0

/-- The actual original individual kernel points are native chosen kernel forks. -/
abbrev kernels (i : Index) : KernelFork (equations i) :=
  KernelFork.ofι (kernel.ι (equations i)) (kernel.condition (equations i))

/-- Every original individual chosen fork retains its native limit witness. -/
def kernelLimits (i : Index) : IsLimit (kernels i) := kernelIsKernel (equations i)

/-- The actual source wide kernel is zero by the original injective scalar-two equation. -/
theorem originalWide_isZero : IsZero (wideJointKernel equations kernels) := by
  have hz : wideJointKernelι equations kernels = 0 := by
    letI := first_equation_mono
    apply (cancel_mono b).mp
    have h := wideJointKernelι_component equations kernels (Sum.inl false)
    simpa only [zero_comp] using h
  letI := wideJointKernelι_mono equations kernels kernelLimits
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (wideJointKernelι equations kernels)).mp
  rw [Category.id_comp, zero_comp, hz]

/-- Zero-preserving tensor transport keeps the actual source wide point zero. -/
theorem mappedOriginalWide_isZero : IsZero (F.obj (wideJointKernel equations kernels)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h : 𝟙 (wideJointKernel equations kernels) = 0 := originalWide_isZero.eq_of_src _ _
  simpa only [F.map_id, F.map_zero] using congrArg (fun m => F.map m) h

/-- The retained original nonzero tensor satisfies every mapped heterogeneous equation. -/
theorem originalTensor_equations (i : Index) : F.map (equations i) w = 0 := by
  cases i with
  | inl j =>
    cases j
    · exact w_joint_equations.1
    · exact w_joint_equations.2
  | inr j =>
    change F.map (0 : Z ⟶ Z) w = 0
    rw [F.map_zero]
    rfl

/-- The original tensor gives a native free-source morphism without a chosen target class. -/
def tensorHom : Z ⟶ F.obj Z :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (F.obj Z) w)

/-- Original tensor equations earn the actual target product-kernel lift. -/
def targetFourHom : Z ⟶ kernel (Pi.lift (fun i => F.map (equations i))) :=
  kernel.lift _ tensorHom
    (by
      apply (comp_familyProduct_zero_iff (fun i => F.map (equations i)) _).mpr
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change (F.map (equations i)).hom (z • w) = 0
      rw [map_smul, originalTensor_equations, smul_zero])

/-- The actual target-kernel lift retains the original tensor morphism. -/
@[reassoc (attr := simp)]
theorem targetFourHom_ι :
    targetFourHom ≫ kernel.ι (Pi.lift (fun i => F.map (equations i))) = tensorHom :=
  kernel.lift_ι _ _ _

/-- The original unit integer yields an actual nonzero target joint-kernel class. -/
def targetFour : kernel (Pi.lift (fun i => F.map (equations i))) := targetFourHom (1 : ℤ)

/-- The target native inclusion retains the literal original tensor1⊗4. -/
theorem targetFour_value :
    kernel.ι (Pi.lift (fun i => F.map (equations i))) targetFour = w := by
  calc
    kernel.ι (Pi.lift (fun i => F.map (equations i))) targetFour = tensorHom (1 : ℤ) :=
      congrArg (fun m => m (1 : ℤ)) targetFourHom_ι
    _ = w := by
      change (1 : ℤ) • w = w
      exact one_smul _ _

/-- The actual target product-kernel class is genuinely nonzero. -/
theorem targetFour_nonzero : targetFour ≠ 0 := by
  intro h
  apply w_nonzero
  calc
    w = kernel.ι (Pi.lift (fun i => F.map (equations i))) targetFour := targetFour_value.symm
    _ = kernel.ι (Pi.lift (fun i => F.map (equations i))) 0 :=
      congrArg (kernel.ι (Pi.lift (fun i => F.map (equations i)))) h
    _ = 0 := map_zero _

/-- The actual tensor family comparison is not epic because it misses that original class. -/
theorem tensorWideComparison_not_epi : ¬ Epi (wideJointKernelComparison F equations kernels) := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp h targetFour
  have hz : wideJointKernelComparison F equations kernels = 0 :=
    mappedOriginalWide_isZero.eq_of_src _ _
  rw [hz] at hx
  change (0 : kernel (Pi.lift (fun i => F.map (equations i)))) = targetFour at hx
  exact targetFour_nonzero hx.symm

/-- The actual local individual-kernel and wide-diagram preservation assumptions cannot all hold. -/
theorem tensor_cannot_preserve_all_original_diagrams :
    ¬ ((∀ i, PreservesLimit (parallelPair (equations i) 0) F) ∧
      PreservesLimit (WidePullbackShape.wideCospan Z (fun i => (kernels i).pt)
        (fun i => (kernels i).ι)) F) := by
  intro h
  letI := wideJointKernelComparison_isIso F equations kernels kernelLimits h.1 h.2
  exact tensorWideComparison_not_epi inferInstance

end MathlibExtTest.NonflatWideJoint

