/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.Analysis.LocallyConvex.ProjectiveTensorProduct.Basic

/-!
# Binary projective seminorm bounds

For arbitrary seminorms on two modules over a nontrivially normed field, the
binary projective seminorm bounds pure tensors and controls every seminorm
with the same pure-tensor bound. The estimates include zero constants and
vanishing seminorms. The seminormed dictionaries used in the proof retain the
original module actions and impose no norm or topology on either factor.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open scoped TensorProduct Topology BigOperators NNReal

namespace TensorProduct.Projective

universe uK uE uF

variable (𝕜 : Type uK) [NontriviallyNormedField 𝕜]
variable (E : Type uE) [AddCommGroup E] [Module 𝕜 E]
variable (F : Type uF) [AddCommGroup F] [Module 𝕜 F]
variable (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)

private def binaryBoundFactorSeminorm : ∀ i, Seminorm 𝕜 (BinaryFactors E F i) := fun
  | .inl _ => p.comp (ULift.moduleEquiv : ULift.{uF} E ≃ₗ[𝕜] E).toLinearMap
  | .inr _ => q.comp (ULift.moduleEquiv : ULift.{uE} F ≃ₗ[𝕜] F).toLinearMap

@[instance_reducible] private def binaryBoundFactorGroup :
    ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) := fun i =>
  AddGroupSeminorm.toSeminormedAddCommGroup
    (binaryBoundFactorSeminorm 𝕜 E F p q i).toAddGroupSeminorm

@[instance_reducible] private def binaryBoundFactorSpace :
    letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
      binaryBoundFactorGroup 𝕜 E F p q
    ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  exact fun i =>
    { toModule := binaryFactorsModule 𝕜 E F i
      norm_smul_le := fun c v =>
        (map_smul_eq_mul (binaryBoundFactorSeminorm 𝕜 E F p q i) c v).le }

@[instance_reducible] private def binaryBoundTensorGroup :
    letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
      binaryBoundFactorGroup 𝕜 E F p q
    letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
      binaryBoundFactorSpace 𝕜 E F p q
    SeminormedAddCommGroup (⨂[𝕜] i, BinaryFactors E F i) := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
    binaryBoundFactorSpace 𝕜 E F p q
  exact AddGroupSeminorm.toSeminormedAddCommGroup
    (PiTensorProduct.projectiveSeminorm (𝕜 := 𝕜) (E := BinaryFactors E F)).toAddGroupSeminorm

@[instance_reducible] private def binaryBoundTensorSpace :
    letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
      binaryBoundFactorGroup 𝕜 E F p q
    letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
      binaryBoundFactorSpace 𝕜 E F p q
    letI := binaryBoundTensorGroup 𝕜 E F p q
    NormedSpace 𝕜 (⨂[𝕜] i, BinaryFactors E F i) := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
    binaryBoundFactorSpace 𝕜 E F p q
  let M : Module 𝕜 (⨂[𝕜] i, BinaryFactors E F i) :=
    PiTensorProduct.module' (R := 𝕜) (R₁ := 𝕜) (s := BinaryFactors E F)
  letI := binaryBoundTensorGroup 𝕜 E F p q
  exact { toModule := M
          norm_smul_le := PiTensorProduct.projectiveSeminorm_smul_le }

private theorem binaryBound_norm_product (m : ∀ i, BinaryFactors E F i) :
    letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
      binaryBoundFactorGroup 𝕜 E F p q
    (∏ i, ‖m i‖) = p (m (.inl ())).down * q (m (.inr ())).down := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  rw [Fintype.prod_sum_type]
  change (∏ u : Unit, p (m (.inl u)).down) * (∏ u : Unit, q (m (.inr u)).down) = _
  simp only [Fintype.prod_unique]

private theorem binaryBound_seminorm_eq_norm (z : E ⊗[𝕜] F) :
    letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
      binaryBoundFactorGroup 𝕜 E F p q
    letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
      binaryBoundFactorSpace 𝕜 E F p q
    letI : SeminormedAddCommGroup (⨂[𝕜] i, BinaryFactors E F i) :=
      binaryBoundTensorGroup 𝕜 E F p q
    letI : NormedSpace 𝕜 (⨂[𝕜] i, BinaryFactors E F i) :=
      binaryBoundTensorSpace 𝕜 E F p q
    seminorm 𝕜 E F p q z = ‖binaryPiEquiv 𝕜 E F z‖ := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
    binaryBoundFactorSpace 𝕜 E F p q
  letI : SeminormedAddCommGroup (⨂[𝕜] i, BinaryFactors E F i) :=
    binaryBoundTensorGroup 𝕜 E F p q
  letI : NormedSpace 𝕜 (⨂[𝕜] i, BinaryFactors E F i) :=
    binaryBoundTensorSpace 𝕜 E F p q
  rfl

/-- For a nontrivially normed field, arbitrary modules E,F and seminorms p,q,
the projective seminorm of a pure tensor is at most p(a)q(b). -/
theorem seminorm_tmul_le (a : E) (b : F) :
    seminorm 𝕜 E F p q (a ⊗ₜ[𝕜] b) ≤ p a * q b := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
    binaryBoundFactorSpace 𝕜 E F p q
  letI : SeminormedAddCommGroup (⨂[𝕜] i, BinaryFactors E F i) :=
    binaryBoundTensorGroup 𝕜 E F p q
  letI : NormedSpace 𝕜 (⨂[𝕜] i, BinaryFactors E F i) :=
    binaryBoundTensorSpace 𝕜 E F p q
  let m : ∀ i, BinaryFactors E F i := fun
    | .inl _ => ULift.up a
    | .inr _ => ULift.up b
  have hs : (binaryPiEquiv 𝕜 E F).symm (PiTensorProduct.tprod 𝕜 m) = a ⊗ₜ[𝕜] b :=
    binaryPiEquiv_symm_tprod 𝕜 E F m
  have hf : binaryPiEquiv 𝕜 E F (a ⊗ₜ[𝕜] b) = PiTensorProduct.tprod 𝕜 m := by
    rw [← hs]
    exact (binaryPiEquiv 𝕜 E F).apply_symm_apply _
  rw [binaryBound_seminorm_eq_norm, hf]
  exact (PiTensorProduct.projectiveSeminorm_tprod_le m).trans
    (le_of_eq (binaryBound_norm_product 𝕜 E F p q m))

/-- For seminorms p,q on arbitrary modules E,F over a nontrivially normed field,
a seminorm r bounded on pure tensors by C p(a)q(b) is bounded on every tensor by
the same multiple of the projective seminorm. The constant and seminorms may vanish. -/
theorem seminorm_le_of_tmul_bound
    (r : Seminorm 𝕜 (E ⊗[𝕜] F)) (C : ℝ≥0)
    (h : ∀ a b, r (a ⊗ₜ[𝕜] b) ≤ (C : ℝ) * p a * q b) :
    r ≤ C • seminorm 𝕜 E F p q := by
  letI : ∀ i, SeminormedAddCommGroup (BinaryFactors E F i) :=
    binaryBoundFactorGroup 𝕜 E F p q
  letI : ∀ i, NormedSpace 𝕜 (BinaryFactors E F i) :=
    binaryBoundFactorSpace 𝕜 E F p q
  letI : SeminormedAddCommGroup (⨂[𝕜] i, BinaryFactors E F i) :=
    binaryBoundTensorGroup 𝕜 E F p q
  letI : NormedSpace 𝕜 (⨂[𝕜] i, BinaryFactors E F i) :=
    binaryBoundTensorSpace 𝕜 E F p q
  let M : Module 𝕜 (E ⊗[𝕜] F) := inferInstance
  letI : SeminormedAddCommGroup (E ⊗[𝕜] F) :=
    AddGroupSeminorm.toSeminormedAddCommGroup r.toAddGroupSeminorm
  letI : NormedSpace 𝕜 (E ⊗[𝕜] F) :=
    { toModule := M
      norm_smul_le := fun c z => (map_smul_eq_mul r c z).le }
  let L := (binaryPiEquiv 𝕜 E F).symm.toLinearMap.compMultilinearMap
    (PiTensorProduct.tprod 𝕜 (s := BinaryFactors E F))
  have hL : ∀ m, ‖L m‖ ≤ (C : ℝ) * ∏ i, ‖m i‖ := by
    intro m
    change r ((binaryPiEquiv 𝕜 E F).symm (PiTensorProduct.tprod 𝕜 m)) ≤ _
    rw [binaryPiEquiv_symm_tprod, binaryBound_norm_product]
    simpa only [mul_assoc] using h (m (.inl ())).down (m (.inr ())).down
  let f := L.mkContinuous (C : ℝ) hL
  have hnorm : ‖f‖ ≤ (C : ℝ) := MultilinearMap.mkContinuous_norm_le L C.coe_nonneg hL
  have hLift : (binaryPiEquiv 𝕜 E F).symm.toLinearMap = PiTensorProduct.lift L :=
    PiTensorProduct.lift.unique' rfl
  intro z
  have hb := PiTensorProduct.norm_eval_le_projectiveSeminorm f (binaryPiEquiv 𝕜 E F z)
  change ‖PiTensorProduct.lift L (binaryPiEquiv 𝕜 E F z)‖ ≤ ‖f‖ * ‖binaryPiEquiv 𝕜 E F z‖ at hb
  rw [← hLift] at hb
  change ‖(binaryPiEquiv 𝕜 E F).symm (binaryPiEquiv 𝕜 E F z)‖ ≤
    ‖f‖ * ‖binaryPiEquiv 𝕜 E F z‖ at hb
  rw [LinearEquiv.symm_apply_apply] at hb
  change r z ≤ (C : ℝ) * seminorm 𝕜 E F p q z
  calc
    r z ≤ ‖f‖ * ‖binaryPiEquiv 𝕜 E F z‖ := hb
    _ ≤ (C : ℝ) * ‖binaryPiEquiv 𝕜 E F z‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = _ := by rw [binaryBound_seminorm_eq_norm]

end TensorProduct.Projective
