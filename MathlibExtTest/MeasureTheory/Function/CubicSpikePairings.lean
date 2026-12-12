/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.CubicSpikePairings
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set Filter
open scoped Topology

local notation "unitSeg" => Set.Icc (0 : ℝ) 1
local notation "spike" => (fun k : ℝ ↦ Set.indicator (Set.Icc 0 (k⁻¹ ^ 3)) (fun _ ↦ k))

-- The vanishing statement applies to complex as well as real tests.
example : Tendsto (fun n : ℕ ↦ ∫ x in unitSeg, Complex.I * (spike ((n : ℝ) + 1) x : ℂ))
    atTop (𝓝 0) := tendsto_pairing_cubic_spikes_of_memLp_two (memLp_const Complex.I)

-- At the first index the spike has height one on the whole interval.
example : (∫ x in unitSeg, x ^ (-2 / 3 : ℝ) * spike 1 x) = 3 := by
  simpa using integrable_power_pairing_cubic_spikes.2 0

-- The power witness is integrable but cannot be square-integrable.
example : IntegrableOn (fun x : ℝ ↦ x ^ (-2 / 3 : ℝ)) unitSeg ∧
    ¬MemLp (fun x : ℝ ↦ x ^ (-2 / 3 : ℝ)) 2 (volume.restrict unitSeg) := by
  obtain ⟨hi, hp⟩ := integrable_power_pairing_cubic_spikes
  refine ⟨hi, fun h ↦ ?_⟩
  have ht := tendsto_pairing_cubic_spikes_of_memLp_two h
  simp_rw [RCLike.ofReal_real_eq_id, id_eq, hp] at ht
  exact (by norm_num : (3 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds ht)

-- No assertion for all L¹ tests can replace the square-integrability assumption.
example : ¬∀ f : ℝ → ℝ, IntegrableOn f unitSeg →
    Tendsto (fun n : ℕ ↦ ∫ x in unitSeg, f x * spike ((n : ℝ) + 1) x) atTop (𝓝 0) := by
  obtain ⟨f, hi, hnot⟩ := exists_integrable_not_tendsto_pairing_cubic_spikes
  exact fun hall ↦ hnot (hall f hi)
