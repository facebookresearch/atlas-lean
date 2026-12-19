/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.HawkingRadiation
import Mathlib.Tactic.NormNum

/-! # Diagnostics for Hawking radiation and Hawking temperature -/

open Filter HawkingRadiation Topology

-- Unit-mass Schwarzschild black hole (M = 1): κ = 1/4, T_H = 1/(8π).
example : schwarzschildSurfaceGravity 1 = 1 / 4 ∧
    schwarzschildHawkingTemperature 1 = 1 / (8 * Real.pi) := by
  unfold schwarzschildSurfaceGravity schwarzschildHawkingTemperature
  constructor <;> ring

-- SI frequency scale equals SI acceleration surface gravity divided by c.
example {G c M : ℝ} (hc : c ≠ 0) :
    schwarzschildFrequencyScaleSI G c M = schwarzschildSurfaceGravitySI G c M / c :=
  schwarzschildFrequencyScaleSI_eq_div_c hc

-- Single-mode Fock-space particle creation under CCR and the Boltzmann ratio at κ = 1/4, ω = 1.
example {α β : ℂ}
    (hccr : (bogoliubovAnnihil α β).comp (bogoliubovCreate α β) -
      (bogoliubovCreate α β).comp (bogoliubovAnnihil α β) = LinearMap.id)
    (hratio : ‖β‖ ^ 2 = Real.exp (-(8 * Real.pi)) * ‖α‖ ^ 2) :
    fockInner inVacuum (bogoliubovNumber α β inVacuum) =
        (((Real.exp (8 * Real.pi) - 1)⁻¹ : ℝ) : ℂ) ∧
      0 < (Real.exp (8 * Real.pi) - 1)⁻¹ := by
  have h8 : 2 * Real.pi * 1 / (1 / 4 : ℝ) = 8 * Real.pi := by ring
  have h := blackHole_radiates_fock (ω := 1) (κ := 1 / 4) one_pos (by norm_num) hccr
    (by rwa [h8])
  rwa [h8] at h

-- Bipartite squeezed vacuum for κ = 1/4, ω = 1 has unit norm and thermal exterior marginal.
example : ‖hawkingSqueezedVacuum (ω := 1) (κ := 1 / 4) one_pos (by norm_num)‖ = 1 :=
  norm_hawkingSqueezedVacuum one_pos (by norm_num)

example (n : ℕ) :
    ∑' m : ℕ, ‖hawkingSqueezedVacuum (ω := 1) (κ := 1 / 4) one_pos (by norm_num) (n, m)‖ ^ 2 =
      hawkingThermalProb 1 (1 / 4) n :=
  hawkingSqueezedVacuum_exterior_marginal one_pos (by norm_num) n

-- Hawking temperature uniqueness in natural units for M = 2: T_H = 1/(16π).
example {T : ℝ} (hT : 0 < T)
    (hspec : (Real.exp (2 * Real.pi * 1 / schwarzschildSurfaceGravity 2) - 1)⁻¹ =
      planckOccupation 1 T) :
    T = 1 / (16 * Real.pi) := by
  have h := (schwarzschild_hawkingTemperature_iff (M := 2) (ω := 1) (T := T)
    (by norm_num) one_pos hT).1.mp hspec
  rw [h]
  unfold schwarzschildHawkingTemperature
  ring

-- Hawking temperature in SI units with unit constants G = c = ħ = k_B = 1 recovers 1/(8πM).
example (M : ℝ) :
    schwarzschildHawkingTemperatureSI 1 1 1 1 M = schwarzschildHawkingTemperature M := by
  unfold schwarzschildHawkingTemperatureSI schwarzschildHawkingTemperature
  ring

-- Oppenheimer–Snyder exponential peeling for M = 1, C = 4/3 (horizon crossing at τ_H = 0).
example :
    Tendsto (fun τ : ℝ =>
        Real.exp (-(schwarzschildSurfaceGravity 1 * OppenheimerSnyder.retardedTime 1 (4 / 3) τ)) /
          (0 - τ))
      (𝓝[<] 0) (𝓝 ((1 / 4) * Real.exp (3 / 2))) := by
  have h := (oppenheimerSnyder_exponential_peeling (M := 1) one_pos (4 / 3)).1
  have hτ : (4 / 3 : ℝ) - 4 * 1 / 3 = 0 := by ring
  have hκ : schwarzschildSurfaceGravity 1 = 1 / 4 := by
    unfold schwarzschildSurfaceGravity; ring
  rw [hτ] at h
  have hlim : schwarzschildSurfaceGravity 1 *
      Real.exp (3 / 2 - schwarzschildSurfaceGravity 1 * 0) = (1 / 4) * Real.exp (3 / 2) := by
    rw [hκ, mul_zero, sub_zero]
  rwa [hlim] at h
