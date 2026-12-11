/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.AgeStructuredHarvesting
import Mathlib.Tactic.NormNum

/-! # Boundary and switching checks for age-structured harvesting -/

@[expose] public section

open AgeStructuredHarvesting Set

-- With unit constant removals, no mortality and zero recruitment, the age-one stock is negative.
-- The upper control box by itself does not enforce the state constraint.
example : rateState (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (2, 1) = -1 := by
  norm_num [rateState, intervalIntegral.integral_const]

-- Before the boundary is reached it is the initial density, not the inflow, that propagates.
example : rateState (fun _ => 0) (fun _ => 7) (fun _ => 0) (fun _ => 3) (1, 2) = 7 := by
  norm_num [rateState]

-- The same positive price gap selects maximal rate at zero stock but allows interior effort.
example : ¬ IsMaxOn (rateHamiltonian 1 0 4 2 0 0 0) (Icc 0 2) 1 ∧
    IsMaxOn (effortHamiltonian 1 0 4 2 0 0) (Icc 0 2) 1 := by
  have h : (1 : ℝ) ∈ Icc 0 2 := by constructor <;> norm_num
  rw [rateHamiltonian_isMaxOn_iff h, effortHamiltonian_isMaxOn_iff h]
  norm_num

-- Recruitment's coefficient has the opposite price orientation: costly inflow switches off.
example : IsMaxOn (fun p : ℝ => Real.exp (-1 * 3) * (2 * p - 4 * p)) (Icc 0 2) 0 := by
  apply (boundary_isMaxOn_iff (M := 2) (p := 0) (by constructor <;> norm_num) 1 3 2 4).mpr
  norm_num

-- Unit multiplier and zero net discount-mortality give the remaining length of the age interval.
example : ratePrice 5 0 (fun _ => 0) (fun _ => 1) (3, 2) = 3 := by
  norm_num [ratePrice, intervalIntegral.integral_const]

-- The zero state solves the implicit effort characteristic with no initial stock or recruitment.
example (A : ℝ) (μ : ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsEffortState A μ (fun _ => 0) w (fun _ => 0) (fun _ => 0) := by
  apply Filter.Eventually.of_forall
  rintro ⟨t, a⟩
  simp [rateState]

-- Under constant mortality the stock derivative vanishes: there is no nonlocal price correction.
example (A r t a m : ℝ) (c w x ℓ : ℝ × ℝ → ℝ) :
    let D := deriv (fun τ => ℓ (τ, a)) t + deriv (fun s => ℓ (t, s)) a
    Real.exp (-r * t) * (D - r * ℓ (t, a) + c (t, a) * w (t, a) - (m + w (t, a)) * ℓ (t, a))
        = 0 ↔ D = (r + m + w (t, a)) * ℓ (t, a) - c (t, a) * w (t, a) := by
  simpa using effort_adjoint_residual_iff A r t a (fun _ _ => m) c w x ℓ

-- A unit stock perturbation over two age units has aggregate derivative two; the local and
-- nonlocal terms both contribute for mortality equal to aggregate stock.
example : HasDerivAt (fun ε : ℝ => totalStock 2 (fun _ => 1 + ε * 1) * (1 + ε * 1)) 4 0 := by
  have h := hasDerivAt_effortMortality (A := 2) (a := 1) (μ := fun E _ => E)
    (x := fun _ => 1) (h := fun _ => 1) intervalIntegrable_const intervalIntegrable_const
    (hasDerivAt_id _)
  norm_num [totalStock, intervalIntegral.integral_const] at h ⊢
  exact h
