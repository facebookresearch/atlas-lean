/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.OverdampedSmoluchowski
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Tests for the current identities and stationary drift in a periodic potential: the uniform
density on a cell of length two with zero potential and unit force, which has nonzero current
`1 / 6` and mean drift `1 / 3`, and whose Gibbs-factor identity is a nontrivial exponential
equation; and the Gibbs equilibrium for the cosine potential with zero force, with
nonconstant potential and density, zero current and zero mean drift.
-/

namespace DomainsTest.Biology.Biophysics.OverdampedSmoluchowski

open MeasureTheory
open WantedExt.Biology.OverdampedSmoluchowskiWanted

/-- Zero potential. -/
private def U₀ : ℝ → ℝ := fun _ => 0

/-- Uniform density on a cell of length two. -/
private noncomputable def P₀ : ℝ → ℝ → ℝ := fun _ _ => 1 / 2

/-- The uniform density is a classical Smoluchowski solution for zero potential and unit
force. -/
private theorem uniform_is_solution :
    IsSmoluchowskiSolution 2 3 (2 / 3) 1 U₀ P₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      show (0 : ℝ) ≤ 1 / 2
      norm_num
    · intro x
      rfl
    · show IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 2
      exact intervalIntegrable_const
    · show (∫ _ in (0 : ℝ)..2, (1 / 2 : ℝ)) = 1
      rw [intervalIntegral.integral_const]
      norm_num [smul_eq_mul]
  · intro t _
    show ContDiff ℝ 2 fun _ : ℝ => (1 / 2 : ℝ)
    exact contDiff_const
  · intro x t _
    have eU : ∀ y, deriv U₀ y = 0 := fun y => deriv_const y 0
    have eP : ∀ y, deriv (fun z => P₀ z t) y = 0 := fun y => deriv_const y (1 / 2)
    have hP0 : ∀ y, P₀ y t = 1 / 2 := fun y => rfl
    have hJ : (fun y => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ y t)
        = fun _ => (1 / 6 : ℝ) := by
      funext y
      unfold probabilityCurrent
      rw [eU y, eP y, hP0 y]
      norm_num
    have hJ0 : deriv (fun y => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ y t) x = 0 := by
      rw [hJ]
      exact deriv_const x (1 / 6)
    rw [hJ0, neg_zero]
    exact hasDerivAt_const t (1 / 2)

/-- The current identities applied to the uniform-density instance. -/
private theorem test_main : let β : ℝ := (1 * 2)⁻¹
    (0 : ℝ) < 2 / 3 ∧ β = (3 * (2 / 3))⁻¹ ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun x => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x t) volume 0 2 ∧
        IntervalIntegrable (fun x => -(deriv U₀ x - 1) / 3 * P₀ x t) volume 0 2) ∧
      (∀ x t, 0 < t →
        DifferentiableAt ℝ (fun y => Real.exp (β * tiltedPotential U₀ 1 y) * P₀ y t) x ∧
        probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x t =
          -(2 / 3) * Real.exp (-β * tiltedPotential U₀ 1 x) *
            deriv (fun y => Real.exp (β * tiltedPotential U₀ 1 y) * P₀ y t) x) ∧
      ((∀ x t, 0 < t → deriv (P₀ x) t = 0) →
        (∀ x t, 0 < t →
          HasDerivAt (fun y => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ y t) 0 x) ∧
        ∃ j : ℝ, (∀ x t, 0 < t → probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x t = j) ∧
          ∀ t, 0 < t → meanDriftVelocity 2 3 1 U₀ P₀ t = 2 * j) :=
  current_eq 2 3 1 2 (2 / 3) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) U₀ contDiff_const (fun _ => rfl) P₀ uniform_is_solution

/-- Positivity of the diffusion coefficient. -/
private theorem test_D_pos : (0 : ℝ) < 2 / 3 :=
  test_main.1

/-- The inverse-temperature identity. -/
private theorem test_beta : ((1 * 2 : ℝ))⁻¹ = (3 * (2 / 3 : ℝ))⁻¹ :=
  test_main.2.1

/-- Interval integrability of the current. -/
private theorem test_integrable_current :
    IntervalIntegrable (fun x => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x 1) volume 0 2 :=
  (test_main.2.2.1 1 one_pos).1

/-- Interval integrability of the drift integrand. -/
private theorem test_integrable_drift :
    IntervalIntegrable (fun x => -(deriv U₀ x - 1) / 3 * P₀ x 1) volume 0 2 :=
  (test_main.2.2.1 1 one_pos).2

/-- The current at the origin is nonzero. -/
private theorem test_current_value :
    probabilityCurrent 3 (2 / 3) 1 U₀ P₀ 0 1 = 1 / 6 := by
  have eU : deriv U₀ 0 = 0 := deriv_const 0 0
  have eP : deriv (fun y => P₀ y 1) 0 = 0 := deriv_const 0 (1 / 2)
  have hP0 : P₀ 0 1 = 1 / 2 := rfl
  unfold probabilityCurrent
  rw [eU, eP, hP0]
  norm_num

/-- Differentiability of the Gibbs-factor integrand. -/
private theorem test_gibbs_diff :
    DifferentiableAt ℝ
      (fun y => Real.exp (((1 * 2 : ℝ))⁻¹ * tiltedPotential U₀ 1 y) * P₀ y 1) 0 :=
  (test_main.2.2.2.1 0 1 one_pos).1

/-- The Gibbs-factor identity evaluates to a nontrivial exponential equation. -/
private theorem test_exp_identity :
    -(2 / 3 : ℝ) * Real.exp (-((1 * 2 : ℝ))⁻¹ * tiltedPotential U₀ 1 0) *
      deriv (fun y => Real.exp (((1 * 2 : ℝ))⁻¹ * tiltedPotential U₀ 1 y) * P₀ y 1) 0
      = 1 / 6 := by
  have h := (test_main.2.2.2.1 0 1 one_pos).2
  rw [test_current_value] at h
  exact h.symm

/-- The stationary consequences for the uniform density, which is time independent. -/
private theorem test_stat :
    (∀ x t, 0 < t → HasDerivAt (fun y => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ y t) 0 x) ∧
      ∃ j : ℝ, (∀ x t, 0 < t → probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x t = j) ∧
        ∀ t, 0 < t → meanDriftVelocity 2 3 1 U₀ P₀ t = 2 * j := by
  have hstat : ∀ x t, 0 < t → deriv (P₀ x) t = 0 := fun x t _ => deriv_const t (1 / 2)
  exact test_main.2.2.2.2 hstat

/-- The spatial derivative of the current vanishes at the origin. -/
private theorem test_stationary_deriv :
    HasDerivAt (fun y => probabilityCurrent 3 (2 / 3) 1 U₀ P₀ y 1) 0 0 :=
  test_stat.1 0 1 one_pos

/-- Any constant current value must be `1 / 6`. -/
private theorem test_j_eq (j : ℝ)
    (hj : ∀ x t, 0 < t → probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x t = j) :
    j = 1 / 6 := by
  have h := hj 0 1 one_pos
  rw [test_current_value] at h
  exact h.symm

/-- The current is constantly `1 / 6`. -/
private theorem test_current_const : ∃ j : ℝ, j = 1 / 6 ∧
    (∀ x t, 0 < t → probabilityCurrent 3 (2 / 3) 1 U₀ P₀ x t = j) := by
  obtain ⟨j, hj, -⟩ := test_stat.2
  exact ⟨j, test_j_eq j hj, hj⟩

/-- The mean drift is `1 / 3`. -/
private theorem test_drift_value : meanDriftVelocity 2 3 1 U₀ P₀ 1 = 1 / 3 := by
  obtain ⟨j, hj, hdrift⟩ := test_stat.2
  have hj6 : j = 1 / 6 := test_j_eq j hj
  have h := hdrift 1 one_pos
  rw [hj6] at h
  norm_num at h
  exact h

/-- Gibbs weight for the cosine potential. -/
private noncomputable def E₂ : ℝ → ℝ := fun x => Real.exp (-Real.cos x)

/-- Partition function over one cosine period. -/
private noncomputable def Z₂ : ℝ := ∫ x in (0 : ℝ)..2 * Real.pi, E₂ x

/-- Gibbs density for the cosine potential. -/
private noncomputable def P₂ : ℝ → ℝ → ℝ := fun x _ => Z₂⁻¹ * E₂ x

/-- The cosine period is positive. -/
private theorem h2pi_pos : (0 : ℝ) < 2 * Real.pi :=
  mul_pos (by norm_num) Real.pi_pos

/-- The Gibbs weight is `C²`. -/
private theorem hEc : ContDiff ℝ 2 E₂ := Real.contDiff_cos.neg.exp

/-- The Gibbs weight is continuous. -/
private theorem hEcont : Continuous E₂ := hEc.continuous

/-- The Gibbs weight is interval integrable over one period. -/
private theorem hE_int : IntervalIntegrable E₂ volume 0 (2 * Real.pi) :=
  hEcont.intervalIntegrable 0 (2 * Real.pi)

/-- The partition function is positive. -/
private theorem hZpos : 0 < Z₂ := by
  have hcont : ContinuousOn E₂ (Set.Icc 0 (2 * Real.pi)) := hEcont.continuousOn
  have hnn : ∀ x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), 0 ≤ E₂ x :=
    fun x _ => le_of_lt (Real.exp_pos (-Real.cos x))
  have hex : ∃ c ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < E₂ c :=
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt h2pi_pos), Real.exp_pos (-Real.cos 0)⟩
  have h := intervalIntegral.integral_pos h2pi_pos hcont hnn hex
  show 0 < ∫ x in (0 : ℝ)..2 * Real.pi, E₂ x
  exact h

/-- Negated cosine is `C²`. -/
private theorem hcosneg : ContDiff ℝ 2 (fun x => -Real.cos x) := Real.contDiff_cos.neg

/-- Negated cosine is differentiable. -/
private theorem hcosneg_diff : Differentiable ℝ (fun x => -Real.cos x) :=
  hcosneg.differentiable (by decide)

/-- The Gibbs weight is differentiable. -/
private theorem hEdiff : Differentiable ℝ E₂ := hEc.differentiable (by decide)

/-- Spatial derivative of negated cosine. -/
private theorem hinner : ∀ y, deriv (fun z => -Real.cos z) y = -deriv Real.cos y := by
  intro y
  have h := ((Real.hasDerivAt_cos y).neg).deriv
  rw [Real.deriv_cos]
  exact h

/-- Spatial derivative of the Gibbs weight. -/
private theorem hE' : ∀ y, deriv E₂ y = E₂ y * (-deriv Real.cos y) := by
  intro y
  have h1 : deriv E₂ y = E₂ y * deriv (fun z => -Real.cos z) y :=
    deriv_exp (hcosneg_diff y)
  rw [h1, hinner y]

/-- Spatial derivative of the Gibbs density slices. -/
private theorem hPt' : ∀ (t y : ℝ), deriv (fun z => P₂ z t) y
    = Z₂⁻¹ * (E₂ y * (-deriv Real.cos y)) := by
  intro t y
  have hbridge : (fun z => P₂ z t) = fun z => Z₂⁻¹ * E₂ z := rfl
  have hcm : deriv (fun z => Z₂⁻¹ * E₂ z) y = Z₂⁻¹ * deriv E₂ y :=
    deriv_const_mul Z₂⁻¹ (hEdiff y)
  rw [hbridge, hcm, hE' y]

/-- Values of the Gibbs density. -/
private theorem hP₂ : ∀ x t, P₂ x t = Z₂⁻¹ * E₂ x := fun _ _ => rfl

/-- The Gibbs equilibrium has zero current. -/
private theorem gibbs_current_zero :
    ∀ t y, probabilityCurrent 1 1 0 Real.cos P₂ y t = 0 := by
  intro t y
  unfold probabilityCurrent
  rw [hPt' t y, hP₂ y t]
  ring

/-- The Gibbs density is a classical Smoluchowski solution for the cosine potential and zero
force. -/
private theorem gibbs_is_solution :
    IsSmoluchowskiSolution (2 * Real.pi) 1 1 0 Real.cos P₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      show (0 : ℝ) ≤ Z₂⁻¹ * E₂ x
      exact mul_nonneg (le_of_lt (inv_pos.mpr hZpos))
        (le_of_lt (Real.exp_pos (-Real.cos x)))
    · intro x
      show P₂ (x + 2 * Real.pi) t = P₂ x t
      have hc : Real.cos (x + 2 * Real.pi) = Real.cos x := Real.cos_add_two_pi x
      have e1 : P₂ (x + 2 * Real.pi) t = Z₂⁻¹ * E₂ (x + 2 * Real.pi) := rfl
      have e2 : P₂ x t = Z₂⁻¹ * E₂ x := rfl
      have eE : E₂ (x + 2 * Real.pi) = E₂ x := by
        show Real.exp (-Real.cos (x + 2 * Real.pi)) = Real.exp (-Real.cos x)
        rw [hc]
      rw [e1, e2, eE]
    · show IntervalIntegrable (fun x => Z₂⁻¹ * E₂ x) volume 0 (2 * Real.pi)
      exact hE_int.const_mul Z₂⁻¹
    · show (∫ x in (0 : ℝ)..2 * Real.pi, Z₂⁻¹ * E₂ x) = 1
      rw [intervalIntegral.integral_const_mul]
      have hZ : (∫ x in (0 : ℝ)..2 * Real.pi, E₂ x) = Z₂ := rfl
      rw [hZ]
      exact inv_mul_cancel₀ (ne_of_gt hZpos)
  · intro t _
    show ContDiff ℝ 2 fun x => Z₂⁻¹ * E₂ x
    have hZc : ContDiff ℝ 2 (fun _ : ℝ => Z₂⁻¹) := contDiff_const
    exact hZc.mul hEc
  · intro x t _
    have hJ : (fun y => probabilityCurrent 1 1 0 Real.cos P₂ y t) = fun _ => (0 : ℝ) :=
      funext (fun y => gibbs_current_zero t y)
    have hJ0 : deriv (fun y => probabilityCurrent 1 1 0 Real.cos P₂ y t) x = 0 := by
      rw [hJ]
      exact deriv_const x 0
    rw [hJ0, neg_zero]
    exact hasDerivAt_const t (Z₂⁻¹ * E₂ x)

/-- The current identities applied to the Gibbs instance. -/
private theorem test_main2 : let β : ℝ := (1 * 1)⁻¹
    (0 : ℝ) < 1 ∧ β = (1 * 1)⁻¹ ∧
      (∀ t, 0 < t →
        IntervalIntegrable (fun x => probabilityCurrent 1 1 0 Real.cos P₂ x t)
          volume 0 (2 * Real.pi) ∧
        IntervalIntegrable (fun x => -(deriv Real.cos x - 0) / 1 * P₂ x t)
          volume 0 (2 * Real.pi)) ∧
      (∀ x t, 0 < t →
        DifferentiableAt ℝ (fun y => Real.exp (β * tiltedPotential Real.cos 0 y) * P₂ y t)
          x ∧
        probabilityCurrent 1 1 0 Real.cos P₂ x t =
          -1 * Real.exp (-β * tiltedPotential Real.cos 0 x) *
            deriv (fun y => Real.exp (β * tiltedPotential Real.cos 0 y) * P₂ y t) x) ∧
      ((∀ x t, 0 < t → deriv (P₂ x) t = 0) →
        (∀ x t, 0 < t →
          HasDerivAt (fun y => probabilityCurrent 1 1 0 Real.cos P₂ y t) 0 x) ∧
        ∃ j : ℝ, (∀ x t, 0 < t → probabilityCurrent 1 1 0 Real.cos P₂ x t = j) ∧
          ∀ t, 0 < t → meanDriftVelocity (2 * Real.pi) 1 0 Real.cos P₂ t
            = 2 * Real.pi * j) :=
  current_eq (2 * Real.pi) 1 1 1 1 0 h2pi_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) Real.cos Real.contDiff_cos (fun x => Real.cos_add_two_pi x) P₂
    gibbs_is_solution

/-- Interval integrability of the Gibbs current. -/
private theorem test_gibbs_integrable :
    IntervalIntegrable (fun x => probabilityCurrent 1 1 0 Real.cos P₂ x 1)
      volume 0 (2 * Real.pi) :=
  (test_main2.2.2.1 1 one_pos).1

/-- Differentiability of the Gibbs-factor integrand. -/
private theorem test_gibbs_factor_diff :
    DifferentiableAt ℝ
      (fun y => Real.exp (((1 * 1 : ℝ))⁻¹ * tiltedPotential Real.cos 0 y) * P₂ y 1) 1 :=
  (test_main2.2.2.2.1 1 1 one_pos).1

/-- The stationary consequences for the Gibbs density, which is time independent. -/
private theorem test_gibbs_stat :
    (∀ x t, 0 < t → HasDerivAt (fun y => probabilityCurrent 1 1 0 Real.cos P₂ y t) 0 x) ∧
      ∃ j : ℝ, (∀ x t, 0 < t → probabilityCurrent 1 1 0 Real.cos P₂ x t = j) ∧
        ∀ t, 0 < t → meanDriftVelocity (2 * Real.pi) 1 0 Real.cos P₂ t
          = 2 * Real.pi * j := by
  have hstat : ∀ x t, 0 < t → deriv (P₂ x) t = 0 := by
    intro x t _
    have h : (P₂ x) = fun _ : ℝ => Z₂⁻¹ * E₂ x := rfl
    rw [h]
    exact deriv_const t (Z₂⁻¹ * E₂ x)
  exact test_main2.2.2.2.2 hstat

/-- Any constant Gibbs current value must be `0`. -/
private theorem test_gibbs_j_eq (j : ℝ)
    (hj : ∀ x t, 0 < t → probabilityCurrent 1 1 0 Real.cos P₂ x t = j) : j = 0 := by
  have h := hj 0 1 one_pos
  rw [gibbs_current_zero 1 0] at h
  exact h.symm

/-- The Gibbs current is constantly `0`. -/
private theorem test_gibbs_current_const : ∃ j : ℝ, j = 0 ∧
    (∀ x t, 0 < t → probabilityCurrent 1 1 0 Real.cos P₂ x t = j) := by
  obtain ⟨j, hj, -⟩ := test_gibbs_stat.2
  exact ⟨j, test_gibbs_j_eq j hj, hj⟩

/-- The Gibbs mean drift is `0`. -/
private theorem test_gibbs_drift_zero :
    meanDriftVelocity (2 * Real.pi) 1 0 Real.cos P₂ 1 = 0 := by
  obtain ⟨j, hj, hdrift⟩ := test_gibbs_stat.2
  have hj0 : j = 0 := test_gibbs_j_eq j hj
  have h := hdrift 1 one_pos
  rw [hj0, mul_zero] at h
  exact h

/-- The Gibbs-weighted density has zero spatial derivative, by the Gibbs-factor identity and
vanishing current. -/
private theorem test_gibbs_weight_deriv_zero :
    deriv (fun y => Real.exp (((1 * 1 : ℝ))⁻¹ * tiltedPotential Real.cos 0 y) * P₂ y 1) 1
      = 0 := by
  have hgibbs := (test_main2.2.2.2.1 1 1 one_pos).2
  rw [gibbs_current_zero 1 1] at hgibbs
  have he : Real.exp (-((1 * 1 : ℝ))⁻¹ * tiltedPotential Real.cos 0 1) ≠ 0 :=
    Real.exp_ne_zero _
  have h0 : (-1 : ℝ) * Real.exp (-((1 * 1 : ℝ))⁻¹ * tiltedPotential Real.cos 0 1) *
      deriv (fun y => Real.exp (((1 * 1 : ℝ))⁻¹ * tiltedPotential Real.cos 0 y) * P₂ y 1) 1
      = 0 := hgibbs.symm
  rcases mul_eq_zero.mp h0 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact absurd h he
  · exact h

end DomainsTest.Biology.Biophysics.OverdampedSmoluchowski
