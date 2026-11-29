/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PoissonNetworkSIR

/-! Tests for positive, finite mean degree, including matching and mismatching parameter sets. -/

open Set
open MathlibExt.Biology.Epidemiology
open Domains.Biology.Epidemiology.PoissonNetworkSIR

namespace DomainsTest.Biology.Epidemiology.PoissonNetworkSIR

-- Zero initial infections allow exact witnesses with all transmission and recovery rates positive.
private theorem classical_stationary (b c : ℝ) :
    SIR.IsSolution b c 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) where
  hasDerivAt_susceptible t _ := by simpa using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_infected t _ := by simpa using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_removed t _ := by simpa using hasDerivAt_const t (0 : ℝ)

private theorem network_stationary :
    IsSolution 4 1 1 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) where
  susceptible_zero := rfl
  infected_zero := rfl
  susceptible_pos _ _ := one_pos
  hasDerivAt_susceptible t _ := by
    simpa [susceptibleRhs] using hasDerivAt_const t (1 : ℝ)
  hasDerivAt_infected t _ := by
    simpa [susceptibleRhs] using hasDerivAt_const t (0 : ℝ)
  removed_eq _ _ := by norm_num

-- Equality on the whole interval gives `b = 4`, `c = 2`, `R₀ = 2` and recovery factor `1/2`.
example : (4 : ℝ) = 4 * 1 ∧ (2 : ℝ) = 1 + 1 ∧ reproductionNumber 4 1 1 = 2 ∧
    (2 : ℝ) < 4 ∧ 1 - ((4 : ℝ) / 2) / 4 = 1 / 2 ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := by
  have h := reparametrization_iff (d := 0) (classical_stationary 4 2) network_stationary
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos rfl rfl rfl
  have hEq : EqOn (susceptibleRhs 4 2 0) (susceptibleRhs (4 * 1) (1 + 1) 0) (Ioc 0 1) := by
    intro s _
    norm_num
  obtain ⟨hb, -, hc, hR, hμ, hγ, hI⟩ := h.2.mp hEq
  have hFactor : (2 : ℝ) * (1 - ((4 : ℝ) / 2) / 4) = 2 * (1 / 2) := by
    rw [← hγ]
    norm_num
  have hR' : reproductionNumber 4 1 1 = 2 := by rw [← hR]; norm_num
  refine ⟨hb, hc, hR', ?_, mul_left_cancel₀ (by norm_num) hFactor, ?_⟩
  · norm_num at hμ ⊢
  · simpa [susceptibleRhs] using hI 0 le_rfl

-- Apply the classical reduction at the initial time, including the endpoint `s = 1`.
example : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (susceptibleRhs 4 2 0 1) 0 :=
  (reparametrization_iff (d := 0) (classical_stationary 4 2) network_stationary
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos rfl rfl rfl).1 0 le_rfl

-- At `s = 1` the logarithmic term vanishes, leaving the initial incidence.
example : susceptibleRhs 4 2 (1 / 10) 1 = -(2 / 5) := by norm_num [susceptibleRhs]

-- Agreement along a stationary trajectory alone does not identify the equations on `(0, 1]`.
example : susceptibleRhs 4 2 0 1 = susceptibleRhs 4 3 0 1 ∧
    ¬ EqOn (susceptibleRhs 4 3 0) (susceptibleRhs (4 * 1) (1 + 1) 0) (Ioc 0 1) := by
  refine ⟨by simp [susceptibleRhs], fun hEq => ?_⟩
  have h := reparametrization_iff (d := 0) (classical_stationary 4 3) network_stationary
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos rfl rfl rfl
  have hc := (h.2.mp hEq).2.2.1
  norm_num at hc

end DomainsTest.Biology.Epidemiology.PoissonNetworkSIR
