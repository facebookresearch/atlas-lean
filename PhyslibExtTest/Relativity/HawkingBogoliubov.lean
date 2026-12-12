/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.HawkingBogoliubov
import Mathlib.Tactic.NormNum

/-! # Diagnostics for Hawking Bogoliubov integrals and Planck spectrum -/

open Filter HawkingRadiation Topology

-- Exact Hawking Boltzmann ratio for unit-mass Schwarzschild surface gravity κ = 1/4 at ω = 1.
example :
    Tendsto (fun ε : ℝ => ‖betaIntegral 1 1 (1 / 4) 1 ε‖ ^ 2 / ‖alphaIntegral 1 1 (1 / 4) 1 ε‖ ^ 2)
      (𝓝[>] 0) (𝓝 (Real.exp (-(8 * Real.pi)))) := by
  convert tendsto_bogoliubov_boltzmann_ratio (ω := 1) (ω' := 1) (κ := 1 / 4) (A := 1)
    one_pos one_pos (by norm_num) one_pos using 2
  congr 1; ring

-- Bogoliubov density difference and strict positivity at κ = 1/4, ω = 1, ω' = 1.
example :
    0 < betaDensity 1 1 (1 / 4) ∧
      alphaDensity 1 1 (1 / 4) - betaDensity 1 1 (1 / 4) = (Real.pi / 2)⁻¹ := by
  have ⟨hpos, hsub, _⟩ := bogoliubov_density_identities (ω := 1) (ω' := 1) (κ := 1 / 4)
    one_pos one_pos (by norm_num)
  refine ⟨hpos, ?_⟩
  rw [hsub]
  congr 1; ring

-- Finite-band integral identity at κ = 1/4, ω = 1, scaled bandwidth W = 1, a = 1.
example :
    (∫ ω' in (1 : ℝ)..Real.exp (Real.pi / 2), alphaDensity 1 ω' (1 / 4)) -
      (∫ ω' in (1 : ℝ)..Real.exp (Real.pi / 2), betaDensity 1 ω' (1 / 4)) = 1 ∧
      0 < ∫ ω' in (1 : ℝ)..Real.exp (Real.pi / 2), betaDensity 1 ω' (1 / 4) := by
  have h := integral_alphaDensity_betaDensity_band (ω := 1) (κ := 1 / 4) (W := 1) (a := 1)
    one_pos (by norm_num) one_pos one_pos
  have hb : (1 : ℝ) * Real.exp (2 * Real.pi * (1 / 4) * 1) = Real.exp (Real.pi / 2) := by
    rw [one_mul]; congr 1; ring
  rw [hb] at h
  exact ⟨h.2.2.1, h.2.2.2.2⟩

-- Greybody-weighted Planck emission is strictly positive for Γ = 1/2.
example {α β : ℂ} (hunit : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 / 2)
    (hratio : ‖β‖ ^ 2 = Real.exp (-(8 * Real.pi)) * ‖α‖ ^ 2) :
    ‖β‖ ^ 2 = (1 / 2) / (Real.exp (8 * Real.pi) - 1) ∧ 0 < ‖β‖ ^ 2 := by
  have h8 : 2 * Real.pi * 1 / (1 / 4 : ℝ) = 8 * Real.pi := by ring
  have h := bogoliubov_planck_spectrum (ω := 1) (κ := 1 / 4) (Γ := 1 / 2)
    one_pos (by norm_num) (by norm_num) hunit (by rwa [h8])
  rwa [h8] at h
