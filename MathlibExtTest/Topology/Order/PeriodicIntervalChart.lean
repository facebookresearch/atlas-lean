/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Order.PeriodicIntervalChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Inverting the chart, matching the ends, and detecting a bad endpoint value -/

open Real Function Filter Set Topology

namespace PeriodicIntervalChartTest

-- The positive interior value 1/2 goes to 4/3, and the inverse takes zero to zero.
example : periodicIntervalChart ⟨1 / 2, by norm_num, by norm_num⟩ = 4 / 3 ∧
    (periodicIntervalChart.symm 0 : ℝ) = 0 := by
  constructor
  · change 2 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) = 4 / 3
    norm_num
  · rw [periodicIntervalChart_symm_coe]; norm_num

-- The original change of variables recovers the function throughout the open period.
example (f : ℝ → ℝ) (t : Ioo (-1 : ℝ) 1) :
    let g (x : ℝ) := f ((sqrt (x ^ 2 + 1) - 1) / x)
    g (2 * (t : ℝ) / (1 - (t : ℝ) ^ 2)) = f t := by
  change f ((sqrt (periodicIntervalChart t ^ 2 + 1) - 1) / periodicIntervalChart t) = f t
  rw [← periodicIntervalChart_symm_coe, OrderIso.symm_apply_apply]

-- A nonconstant periodic input has the same limit at each infinity.
example : let g (x : ℝ) := cos (π * ((sqrt (x ^ 2 + 1) - 1) / x))
          Tendsto g atTop (𝓝 (-1)) ∧ Tendsto g atBot (𝓝 (-1)) := by
  let f (x : ℝ) := cos (π * x)
  let g (x : ℝ) := f ((sqrt (x ^ 2 + 1) - 1) / x)
  have hp : Periodic f 2 := by
    intro x
    simp [f, mul_add, mul_comm π 2]
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h := (continuous_periodic_iff_interval_chart (g := g) hp (by simp [g]) (fun _ _ ↦ rfl)).mp hf
  simpa [f, g] using And.intro h.2.1 h.2.2.1

-- In the reverse direction a single specified common limit suffices.
example (f g : ℝ → ℝ) (hp : Periodic f 2) (h₀ : g 0 = f 0)
    (h : ∀ x ≠ 0, g x = f ((sqrt (x ^ 2 + 1) - 1) / x)) (hc : Continuous g)
    (hlim : Tendsto g (atTop ⊔ atBot) (𝓝 (f 1))) : Continuous f := by
  have he : f 1 = f (-1) := by convert hp (-1) using 1; norm_num
  exact (continuous_periodic_iff_interval_chart hp h₀ h).mpr
    ⟨hc, (tendsto_sup.mp hlim).1, he ▸ (tendsto_sup.mp hlim).2, he⟩

open Classical in
private noncomputable def spike (x : ℝ) : ℝ := if ∃ k : ℤ, x = 2 * k + 1 then 1 else 0

private theorem periodic_spike : Periodic spike 2 := by
  intro x
  have he : (∃ k : ℤ, x + 2 = 2 * k + 1) ↔ ∃ k : ℤ, x = 2 * k + 1 := by
    constructor
    · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast; linarith
    · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; push_cast; linarith
  unfold spike
  split_ifs with hleft hright hright
  · rfl
  · exact (hright (he.mp hleft)).elim
  · exact (hleft (he.mpr hright)).elim
  · rfl

private theorem spike_zero {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : spike x = 0 := by
  have h : ¬ ∃ k : ℤ, x = 2 * k + 1 := by
    rintro ⟨k, hk⟩
    have hu : (k : ℝ) < 0 := by linarith [hx.2]
    have hl : (-1 : ℝ) < k := by linarith [hx.1]
    have h₁ : k < 0 := by exact_mod_cast hu
    have h₂ : -1 < k := by exact_mod_cast hl
    omega
  simp [spike, h]

-- The transformed function is identically zero, but the periodic endpoint value is one.
-- Continuity of the transformed function alone therefore does not imply continuity of the input.
example : ¬ Continuous spike := by
  have h₀ : (0 : ℝ) = spike 0 := (spike_zero (by norm_num)).symm
  have h (x : ℝ) (_ : x ≠ 0) : (0 : ℝ) = spike ((sqrt (x ^ 2 + 1) - 1) / x) := by
    rw [← periodicIntervalChart_symm_coe]
    exact (spike_zero (periodicIntervalChart.symm x).property).symm
  intro hc
  have he := (continuous_periodic_iff_interval_chart (g := fun _ ↦ 0) periodic_spike h₀ h).mp hc
  have ht := he.2.1
  have bad := tendsto_nhds_unique tendsto_const_nhds ht
  have h₁ : spike 1 = 1 := by simp [spike]
  linarith

end PeriodicIntervalChartTest
