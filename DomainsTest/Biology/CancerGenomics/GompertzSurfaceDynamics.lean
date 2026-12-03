/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GompertzSurfaceDynamics
import Mathlib.Tactic.NormNum

/-! Boundary examples for absorbed forward trajectories and integral objectives. -/

open Set MeasureTheory Domains.Biology.CancerGenomics.GompertzSurfaceLoss

namespace DomainsTest.Biology.CancerGenomics.GompertzSurfaceDynamics

-- Equality in the boundary condition is allowed. This checks the actual augmented field.
example : growth 1 (Real.exp 2) 1 1 - 1 * 1 = 0 := by simp [growth]; norm_num

-- With negative net rate the signed root at time 3 log 4 is -1/2, past its first zero
-- at time 3 log 2. Cubing without truncating would give a negative volume.
example : rootProfile (-1) 1 1 (3 * Real.log 4) = -(1 / 2) ∧
    (max 0 (rootProfile (-1) 1 1 (3 * Real.log 4))) ^ 3 = 0 := by
  have h : rootProfile (-1) 1 1 (3 * Real.log 4) = -(1 / 2) := by
    rw [rootProfile, show -1 * (3 * Real.log 4) / 3 = -Real.log 4 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h]; norm_num

-- For positive net rate, the positive threshold is an equilibrium and its two neighbouring
-- test points have opposite drift. Here κ/r=2, so the threshold is 8, not 2.
example : earlyGrowth 1 2 1 = -1 ∧ earlyGrowth 1 2 8 = 0 ∧ earlyGrowth 1 2 27 = 9 := by
  have h (a : ℝ) (ha : 0 ≤ a) : (a ^ 3) ^ (2 / 3 : ℝ) = a ^ 2 := by
    rw [← Real.rpow_natCast_mul ha]; norm_num
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 (by norm_num)
  norm_num at h₂ h₃
  norm_num [earlyGrowth, h₂, h₃]

-- A positive input need not decrease on the instantaneous jump, but the early phase always
-- starts precisely at the residual produced by that jump.
example : (max 0 (rootProfile (-1) 2 (resection (1 / 2) 1 1) 0)) ^ 3 = 3 / 2 := by
  rw [absorbedProfile_resection_zero (by norm_num) (by norm_num) (by norm_num)]
  norm_num [resection]

-- Zero sensitivity makes the entire interval a tie, even with unused budget.
example (T : ℝ) (u : ℝ → ℝ) : terminalVolume T 2 (sensitivity 0 0 1) u = 2 := by
  simp [sensitivity, terminalVolume]

/-- With unit capacity and half-unit budget, a constant intermediate control minimizes the
terminal state for constant unit sensitivity; it is not bang–bang. -/
public theorem intermediateControlOnTie :
    AdmissibleControl 1 1 (1 / 2) (fun _ ↦ 1 / 2) ∧
      IsMinOn (terminalVolume 1 1 (fun _ ↦ 1))
        {w | AdmissibleControl 1 1 (1 / 2) w} (fun _ ↦ 1 / 2) := by
  have hi : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Icc 0 1) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hs : (∫ _ : ℝ in Icc 0 1, (1 / 2 : ℝ)) = 1 / 2 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  apply constantWeight_minimizes (by norm_num) (by norm_num) _ hs
  exact ⟨hi, Filter.Eventually.of_forall (fun _ ↦ ⟨by norm_num, by norm_num⟩), hs.le⟩

-- With capacity one and budget two on a unit interval, using the cap everywhere is
-- feasible and optimal for any nonnegative continuous weight. The budget need not bind.
example (ψ : ℝ → ℝ) (hc : ContinuousOn ψ (Icc 0 1)) (hψ : ∀ t ∈ Icc 0 1, 0 ≤ ψ t) :
    AdmissibleControl 1 1 2 (fun _ ↦ 1) ∧ ∀ u, AdmissibleControl 1 1 2 u →
      terminalVolume 1 1 ψ (fun _ ↦ 1) ≤ terminalVolume 1 1 ψ u :=
  constantCap_minimizes (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc hψ

end DomainsTest.Biology.CancerGenomics.GompertzSurfaceDynamics
