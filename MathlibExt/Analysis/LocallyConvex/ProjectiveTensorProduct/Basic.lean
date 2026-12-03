/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.UniformFilterBasis

/-!
# Binary projective tensors of spaces with their original topologies

The carrier is the original binary tensor product. Every pair of continuous
seminorms on the original factor topologies gives a genuine finite-representation
projective seminorm. Their full family generates the additive uniformity used
for the separated completion. Neither factor is required to carry a norm.

The factors have independent universes. Both are lifted only inside the
stock two-factor PiTensorProduct construction; the result is transported back
to the original binary carrier. Temporary seminormed dictionaries implement
an individual seminorm and do not replace either original factor topology.
For locally convex factors the family below is the original projective topology.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped TensorProduct Topology
namespace TensorProduct.Projective
universe uK uE uF

/-- The two independently-universed factors used only for the stock finite-factor construction. -/
abbrev BinaryFactors (E : Type uE) (F : Type uF) : Unit ⊕ Unit → Type (max uE uF) :=
  Sum.elim (fun _ => ULift.{uF} E) (fun _ => ULift.{uE} F)

instance binaryFactorsAddCommGroup (E : Type uE) [AddCommGroup E]
    (F : Type uF) [AddCommGroup F] : ∀ i, AddCommGroup (BinaryFactors E F i)
  | .inl _ => inferInstanceAs (AddCommGroup (ULift.{uF} E))
  | .inr _ => inferInstanceAs (AddCommGroup (ULift.{uE} F))

instance binaryFactorsModule (𝕜 : Type uK) [Semiring 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] : ∀ i, Module 𝕜 (BinaryFactors E F i)
  | .inl _ => inferInstanceAs (Module 𝕜 (ULift.{uF} E))
  | .inr _ => inferInstanceAs (Module 𝕜 (ULift.{uE} F))

/-- The stock identification with two singleton factors, retaining the original binary tensor. -/
def binaryPiEquiv (𝕜 : Type uK) [CommSemiring 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] :
    E ⊗[𝕜] F ≃ₗ[𝕜] ⨂[𝕜] i, BinaryFactors E F i :=
  (TensorProduct.congr
    ((ULift.moduleEquiv : ULift.{uF} E ≃ₗ[𝕜] E).symm.trans
      (PiTensorProduct.subsingletonEquiv (R := 𝕜)
        (s := fun _ : Unit => ULift.{uF} E) ()).symm)
    ((ULift.moduleEquiv : ULift.{uE} F ≃ₗ[𝕜] F).symm.trans
      (PiTensorProduct.subsingletonEquiv (R := 𝕜)
        (s := fun _ : Unit => ULift.{uE} F) ()).symm)).trans
    (PiTensorProduct.tmulEquivDep 𝕜 (BinaryFactors E F))

/-- The reverse identification has the actual original values of both factors on pure tensors. -/
theorem binaryPiEquiv_symm_tprod (𝕜 : Type uK) [CommSemiring 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F]
    (m : ∀ i, BinaryFactors E F i) :
    (binaryPiEquiv 𝕜 E F).symm (PiTensorProduct.tprod 𝕜 m) =
      (m (.inl ())).down ⊗ₜ[𝕜] (m (.inr ())).down := by
  let eL := (ULift.moduleEquiv : ULift.{uF} E ≃ₗ[𝕜] E).symm.trans
    (PiTensorProduct.subsingletonEquiv (R := 𝕜)
      (s := fun _ : Unit => ULift.{uF} E) ()).symm
  let eR := (ULift.moduleEquiv : ULift.{uE} F ≃ₗ[𝕜] F).symm.trans
    (PiTensorProduct.subsingletonEquiv (R := 𝕜)
      (s := fun _ : Unit => ULift.{uE} F) ()).symm
  let mL : Unit → ULift.{uF} E := fun i => m (.inl i)
  let mR : Unit → ULift.{uE} F := fun i => m (.inr i)
  have hsplit :
      (PiTensorProduct.tmulEquivDep 𝕜 (BinaryFactors E F)).symm
        (PiTensorProduct.tprod 𝕜 m) =
      PiTensorProduct.tprod 𝕜 mL ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 mR :=
    PiTensorProduct.tmulEquivDep_symm_apply (R := 𝕜) (N := BinaryFactors E F) m
  have hcongr := TensorProduct.congr_symm_tmul eL eR
    (PiTensorProduct.tprod 𝕜 mL) (PiTensorProduct.tprod 𝕜 mR)
  change (TensorProduct.congr eL eR).symm
    ((PiTensorProduct.tmulEquivDep 𝕜 (BinaryFactors E F)).symm
      (PiTensorProduct.tprod 𝕜 m)) = _
  rw [hsplit, hcongr]
  change (ULift.moduleEquiv : ULift.{uF} E ≃ₗ[𝕜] E)
      (PiTensorProduct.subsingletonEquiv (R := 𝕜)
        (s := fun _ : Unit => ULift.{uF} E) () (PiTensorProduct.tprod 𝕜 mL)) ⊗ₜ[𝕜]
    (ULift.moduleEquiv : ULift.{uE} F ≃ₗ[𝕜] F)
      (PiTensorProduct.subsingletonEquiv (R := 𝕜)
        (s := fun _ : Unit => ULift.{uE} F) () (PiTensorProduct.tprod 𝕜 mR)) =
    (mL ()).down ⊗ₜ[𝕜] (mR ()).down
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod (R := 𝕜)
      (s := fun _ : Unit => ULift.{uF} E) () mL,
    PiTensorProduct.subsingletonEquiv_apply_tprod (R := 𝕜)
      (s := fun _ : Unit => ULift.{uE} F) () mR]
  rfl

/-- The actual projective seminorm for two arbitrary seminorms, including degenerate ones. -/
def seminorm (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) : Seminorm 𝕜 (E ⊗[𝕜] F) := by
  let pLift : Seminorm 𝕜 (ULift.{uF} E) :=
    p.comp (ULift.moduleEquiv : ULift.{uF} E ≃ₗ[𝕜] E).toLinearMap
  let qLift : Seminorm 𝕜 (ULift.{uE} F) :=
    q.comp (ULift.moduleEquiv : ULift.{uE} F ≃ₗ[𝕜] F).toLinearMap
  let factorSeminorm : ∀ i, Seminorm 𝕜 (BinaryFactors E F i) := fun
    | .inl _ => pLift
    | .inr _ => qLift
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) := fun i =>
    AddGroupSeminorm.toSeminormedAddCommGroup (factorSeminorm i).toAddGroupSeminorm
  letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) := fun i =>
    { toModule := binaryFactorsModule 𝕜 E F i
      norm_smul_le := fun c v => (map_smul_eq_mul (factorSeminorm i) c v).le }
  exact (PiTensorProduct.projectiveSeminorm (𝕜 := 𝕜) (E := BinaryFactors E F)).comp
    (binaryPiEquiv 𝕜 E F).toLinearMap

/-- All seminorms continuous on the original factor topology. -/
abbrev ContinuousSeminorms (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :=
  {p : Seminorm 𝕜 E // Continuous p}

/-- Every continuous pair uses the original topology of each independent factor. -/
abbrev SeminormPairs (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  ContinuousSeminorms 𝕜 E × ContinuousSeminorms 𝕜 F

/-- The full binary projective family on the original algebraic tensor carrier. -/
def family (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    SeminormFamily 𝕜 (E ⊗[𝕜] F) (SeminormPairs 𝕜 E F) :=
  fun pq => seminorm 𝕜 E F pq.1.1 pq.2.1

/-- The additive uniformity computed from all original continuous factor seminorms. -/
@[instance_reducible]
def uniformSpace (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    UniformSpace (E ⊗[𝕜] F) :=
  (family 𝕜 E F).moduleFilterBasis.toAddGroupFilterBasis.uniformSpace

/-- The computed tensor topology is generated by exactly the full original projective family. -/
theorem withSeminorms (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    WithSeminorms (family 𝕜 E F)
      (topology := (uniformSpace 𝕜 E F).toTopologicalSpace) := by
  let : TopologicalSpace (E ⊗[𝕜] F) := (uniformSpace 𝕜 E F).toTopologicalSpace
  exact ⟨rfl⟩

/-- The computed additive uniformity is compatible with the original tensor group operations. -/
theorem isUniformAddGroup (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
    IsUniformAddGroup (E ⊗[𝕜] F) :=
  (family 𝕜 E F).moduleFilterBasis.toAddGroupFilterBasis.isUniformAddGroup

/-- The actual separated completion of the original binary projective tensor. -/
abbrev Completion (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  @UniformSpace.Completion (E ⊗[𝕜] F) (uniformSpace 𝕜 E F)

/-- Stock completion extends the original tensor additive group. -/
@[instance_reducible]
def completionAddCommGroup (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    AddCommGroup (Completion 𝕜 E F) := by
  letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  letI : IsUniformAddGroup (E ⊗[𝕜] F) := isUniformAddGroup 𝕜 E F
  exact inferInstance

/-- Stock completion extends the original scalar action for the computed projective uniformity. -/
@[instance_reducible]
def completionModule (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
    (E : Type uE) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (F : Type uF) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
    Module 𝕜 (Completion 𝕜 E F) := by
  letI : UniformSpace (E ⊗[𝕜] F) := uniformSpace 𝕜 E F
  letI : IsUniformAddGroup (E ⊗[𝕜] F) := isUniformAddGroup 𝕜 E F
  letI : ContinuousSMul 𝕜 (E ⊗[𝕜] F) := (family 𝕜 E F).moduleFilterBasis.continuousSMul
  letI : UniformContinuousConstSMul 𝕜 (E ⊗[𝕜] F) :=
    uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (E ⊗[𝕜] F)
  letI : AddCommGroup (Completion 𝕜 E F) := completionAddCommGroup 𝕜 E F
  exact UniformSpace.Completion.instModule

end TensorProduct.Projective
