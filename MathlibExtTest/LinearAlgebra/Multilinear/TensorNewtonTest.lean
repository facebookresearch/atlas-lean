/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Multilinear.TensorNewton

/-!
# Scalar clients for the tensor Newton iteration

The order-three identity system with right-hand side one moves from two to one in its
first iteration and then stops. The active set is empty, so this run exercises the
coordinate line search and the stopping rule. The nonstationarity check is a standalone
check of the prescribed sequence. The later examples check the library interfaces and
boundary conditions separately.
-/

open Filter MultilinearSystem
open scoped Topology

private abbrev identity : Tensor 3 1 := tensorIdentity

private def rhs : Fin 1 → ℝ := fun _ => 1

private def scalarRun (k : ℕ) : Fin 1 → ℝ := fun _ => if k = 0 then 2 else 1

private lemma identity_polynomial (i : Fin 1) :
    tensorPolynomial identity i = MvPolynomial.X i ^ 2 := by
  classical
  rw [tensorPolynomial, Fintype.sum_eq_single (fun _ => i)]
  · simp [tensorIdentity, pow_two]
  · exact fun t ht => (ht (Subsingleton.elim t _)).elim

private lemma scalar_residual (x : Fin 1 → ℝ) (i : Fin 1) :
    systemResidual identity rhs x i = x i ^ 2 - 1 := by
  rw [systemResidual_apply_eq_eval, identity_polynomial]
  simp [rhs]

private lemma scalar_active (x : Fin 1 → ℝ) (j : Fin 1) :
    activeIndices identity rhs x j = ∅ := by
  ext i
  simp [mem_activeIndices, Subsingleton.elim i j]

private lemma first_coordinate_acceptance :
    IsLeast {r : ℕ | 0 ≤ systemResidual identity rhs
      (coordinateTrial (scalarRun 0) 0 ((1 / 2 : ℝ) ^ r)) 0} 1 := by
  constructor
  · change 0 ≤ systemResidual identity rhs (coordinateTrial (scalarRun 0) 0 ((1 / 2 : ℝ) ^ 1)) 0
    rw [scalar_residual]
    norm_num [coordinateTrial, scalarRun]
  · intro r hr
    change 0 ≤ systemResidual identity rhs (coordinateTrial (scalarRun 0) 0 ((1 / 2 : ℝ) ^ r)) 0 at hr
    by_contra h
    have : r = 0 := by omega
    subst r
    rw [scalar_residual] at hr
    norm_num [coordinateTrial, scalarRun] at hr

private lemma scalar_first_step :
    IterationStep identity rhs (1 / 2) (1 / 2) (scalarRun 0) (scalarRun 1) := by
  right
  have hres (i : Fin 1) : systemResidual identity rhs (scalarRun 0) i = 3 := by
    rw [scalar_residual]
    norm_num [scalarRun]
  refine ⟨?_, 0, 1, 0, ?_, first_coordinate_acceptance, ?_, ?_, ?_, ?_⟩
  · intro h
    have hz : systemResidual identity rhs (scalarRun 0) 0 = 0 := congrFun h 0
    rw [hres] at hz
    norm_num at hz
  · intro i
    rw [hres, hres]
  · apply isLeast_bot_iff.mpr
    simp [scalar_active]
  · norm_num [scalarRun]
  · simp [scalar_active]
  · intro i hi
    rw [hres] at hi
    norm_num at hi

private lemma scalarRun_generated : GeneratedSequence identity rhs (1 / 2) (1 / 2) scalarRun := by
  refine ⟨fun i => by norm_num [scalarRun], fun i => by rw [scalar_residual]; norm_num [scalarRun], ?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    exact scalar_first_step
  · left
    constructor
    · funext i
      rw [scalar_residual]
      norm_num [scalarRun, hk]
    · funext i
      simp [scalarRun, hk]

private lemma zero_real_spectralRadius : IsRealSpectralRadius (0 : Tensor 3 1) 0 := by
  constructor
  · refine ⟨0, rhs, ⟨?_, fun i => ?_⟩, abs_zero.symm⟩
    · intro h
      have hz : rhs 0 = 0 := congrFun h 0
      simp [rhs] at hz
    · simp [tensorValue]
  · rintro _ ⟨l, v, ⟨hv, h⟩, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    have hprod : l * v i ^ (3 - 1) = 0 := by
      simpa [tensorValue] using (h i).symm
    have hl : l = 0 := (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero _ hi)
    simp [hl]

private lemma identity_nonsingular : IsNonsingularMTensor identity := by
  exact ⟨1, 0, 0, fun _ _ => le_rfl, zero_real_spectralRadius, zero_lt_one, fun i t => by simp⟩

private lemma scalarRun_tendsto : Tendsto scalarRun atTop (𝓝 rhs) := by
  apply tendsto_atTop_of_eventually_const (i₀ := 1)
  intro k hk
  have h : k ≠ 0 := Nat.ne_of_gt hk
  funext i
  simp [scalarRun, rhs, h]

-- Standalone check that the prescribed sequence moves.
example : scalarRun 0 ≠ scalarRun 1 := by
  intro h
  have h0 := congrFun h (0 : Fin 1)
  norm_num [scalarRun] at h0

example : systemResidual identity rhs rhs = 0 :=
  systemResidual_eq_zero_of_mapClusterPt_of_isZTensor (by decide) identity rhs
    identity_nonsingular.isZTensor (fun _ => zero_le_one) _ _ (by norm_num) (by norm_num)
    scalarRun scalarRun_generated rhs scalarRun_tendsto.mapClusterPt

example : systemResidual identity rhs rhs = 0 :=
  systemResidual_eq_zero_of_tendsto (by decide) identity rhs identity_nonsingular
    (fun _ => zero_le_one) _ _ (by norm_num) (by norm_num)
    scalarRun scalarRun_generated rhs scalarRun_tendsto

example : ∃ xStar, Tendsto scalarRun atTop (𝓝 xStar) ∧ systemResidual identity rhs xStar = 0 :=
  exists_tendsto_systemResidual_eq_zero (by decide) identity rhs identity_nonsingular
    (fun _ => zero_le_one) _ _ (by norm_num) (by norm_num) scalarRun scalarRun_generated

-- Standalone interface checks for this tensor and the starting point.
example : (tensorPolynomial identity 0).IsHomogeneous 2 :=
  tensorPolynomial_isHomogeneous identity 0

example : tensorValue identity (scalarRun 0) 0 = 4 := by
  rw [tensorValue_eq_eval, identity_polynomial]
  norm_num [scalarRun]

example : MetaMathlibExt.jacobianMatrix (systemResidual identity rhs) (scalarRun 0) 0 0 = 4 := by
  rw [jacobianMatrix_eq_map_regularFunctionJacobian, Matrix.map_apply,
    MvPolynomial.RegularFunction.Jacobian_apply, identity_polynomial, pow_two,
    MvPolynomial.pderiv_mul]
  norm_num [scalarRun]

example : restrictedJacobian identity rhs (scalarRun 0) 0 = 0 := by
  funext i j
  have hi := i.property
  simp [scalar_active] at hi

example : scalarRun 0 + (1 / 2 : ℝ) • newtonDirection identity rhs (scalarRun 0) 0 =
    scalarRun 0 := by
  funext i
  simp [newtonDirection, scalar_active]

-- Standalone boundary control. The exponent-zero trial misses the feasible set.
example : ¬ 0 ≤ systemResidual identity rhs (coordinateTrial (scalarRun 0) 0 1) 0 := by
  rw [scalar_residual]
  norm_num [coordinateTrial, scalarRun]

-- Standalone boundary control. A zero starting point fails residual feasibility.
example : ¬ ∃ x : ℕ → Fin 1 → ℝ, x 0 = 0 ∧ GeneratedSequence identity rhs (1 / 2) (1 / 2) x := by
  rintro ⟨x, hzero, hx⟩
  have hfeasible := hx.2.1 0
  rw [hzero, scalar_residual] at hfeasible
  norm_num at hfeasible

-- Standalone sign control. A positive off-diagonal entry fails the Z-tensor condition.
example : ¬ IsZTensor (fun _ _ => 1 : Tensor 3 2) := by
  intro h
  have hoff := h 0 (fun _ => 1) (by decide)
  norm_num at hoff
