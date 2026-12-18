/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoPatchRandomInflationTendstoLogDivRandomSwitchingRate
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (IsTwoPatchSolution)
open Domains.Biology.Ecology.TwoPatchRandomInflation (randomSwitchingRate)
open WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted

namespace DomainsTest.Biology.Ecology.TwoPatchRandomInflationTendstoLogDivRandomSwitchingRate

-- With durations `1, 1, 1, …` the signal is `1` on `[0, 1)` and `-1` on `[1, 2)`.
example : durationSignal (fun _ => 1) (1 / 2) = 1 := by
  unfold durationSignal
  split_ifs with h
  · rfl
  · exact absurd ⟨0, by norm_num⟩ h

example : durationSignal (fun _ => 1) (3 / 2) = -1 := by
  unfold durationSignal
  split_ifs with h
  · obtain ⟨j, h1, h2⟩ := h
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1 h2
    push_cast at h1 h2
    rcases Nat.lt_or_ge j 1 with hj | hj
    · rw [Nat.lt_one_iff.1 hj] at h2
      norm_num at h2
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
  · rfl

-- The uniform law on `[1, 2]`, and independent durations of that law: the coordinates of a
-- sequence drawn from the product measure.
private noncomputable abbrev unif : Measure ℝ := volume.restrict (Icc (1 : ℝ) 2)

private instance : IsProbabilityMeasure unif :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num⟩

private noncomputable abbrev P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => unif

private lemma map_eval (n : ℕ) : P₀.map (fun ω => ω n) = unif :=
  Measure.infinitePi_map_eval _ n

-- The hypotheses of the theorem hold for these durations.
private lemma hyps :
    (∀ n, Measurable fun ω : ℕ → ℝ => ω n) ∧ iIndepFun (fun n (ω : ℕ → ℝ) => ω n) P₀ ∧
      (∀ n, IdentDistrib (fun ω : ℕ → ℝ => ω n) (fun ω => ω 0) P₀ P₀) ∧
      (∀ᵐ ω ∂P₀, 0 ≤ ω 0) ∧ Integrable (fun ω : ℕ → ℝ => ω 0) P₀ ∧
      P₀ {ω | ω 0 = 0} = 0 := by
  refine ⟨fun n => measurable_pi_apply n,
    iIndepFun_infinitePi (P := fun _ => unif) (X := fun _ => id) fun _ => measurable_id,
    fun n => ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [map_eval, map_eval]⟩, ?_, ?_, ?_⟩
  · refine (ae_map_iff (measurable_pi_apply 0).aemeasurable
      (measurableSet_le measurable_const measurable_id)).1 ?_
    rw [map_eval]
    exact (ae_restrict_mem measurableSet_Icc).mono fun x hx =>
      (zero_le_one.trans hx.1 : (0 : ℝ) ≤ x)
  · refine (integrable_map_measure aestronglyMeasurable_id
      (measurable_pi_apply 0).aemeasurable).1 ?_
    rw [map_eval]
    exact continuous_id.integrableOn_Icc
  · have h : {ω : ℕ → ℝ | ω 0 = 0} = (fun ω : ℕ → ℝ => ω 0) ⁻¹' {0} := rfl
    rw [h, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), map_eval,
      Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null inter_subset_left Real.volume_singleton

-- A stationary log-ratio law exists; it gives no mass outside `[-(1/2) arsinh 1, (1/2) arsinh 1]`.
example : ∃ ν : Measure ℝ, IsStationaryLogRatioLaw 1 (P₀.map fun ω => ω 0) ν ∧
    ν (Icc (-(Real.arsinh 1 / 2)) (Real.arsinh 1 / 2))ᶜ = 0 := by
  obtain ⟨ν, hν, -, -⟩ := tendsto_log_div_randomSwitchingRate (ε := 1 / 2) (m := 1)
    (by norm_num) (by norm_num) one_pos hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2
  refine ⟨ν, hν, ?_⟩
  simpa using hν.2.1

-- Any two stationary log-ratio laws are equal.
example (ν₁ ν₂ : Measure ℝ) (h₁ : IsStationaryLogRatioLaw 1 (P₀.map fun ω => ω 0) ν₁)
    (h₂ : IsStationaryLogRatioLaw 1 (P₀.map fun ω => ω 0) ν₂) : ν₁ = ν₂ := by
  obtain ⟨ν, -, huniq, -⟩ := tendsto_log_div_randomSwitchingRate (ε := 1 / 2) (m := 1)
    (by norm_num) (by norm_num) one_pos hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2
  rw [huniq ν₁ h₁, huniq ν₂ h₂]

-- From `x(0) = (1, 2)`, almost surely the model has a solution.
example : ∀ᵐ ω ∂P₀, ∃ x : ℝ → ℝ × ℝ,
    IsTwoPatchSolution (fun t => durationSignal ω t - 1 / 2)
      (fun t => -durationSignal ω t - 1 / 2) 1 x ∧ x 0 = (1, 2) := by
  obtain ⟨ν, -, -, hgrowth⟩ := tendsto_log_div_randomSwitchingRate (ε := 1 / 2) (m := 1)
    (by norm_num) (by norm_num) one_pos hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2
  filter_upwards [hgrowth (1, 2) one_pos two_pos] with ω hω
  exact hω.1

-- Almost surely both densities of every solution from `(1, 2)` grow at the rate of the
-- stationary law, so `(1/t) log (x₁(t) / x₂(t)) → 0`.
example : ∃ ν : Measure ℝ, IsStationaryLogRatioLaw 1 (P₀.map fun ω => ω 0) ν ∧
    ∀ᵐ ω ∂P₀, ∀ x : ℝ → ℝ × ℝ,
      IsTwoPatchSolution (fun t => durationSignal ω t - 1 / 2)
        (fun t => -durationSignal ω t - 1 / 2) 1 x → x 0 = (1, 2) →
      Tendsto (fun t => Real.log (x t).1 / t) atTop
          (𝓝 (randomSwitchingRate (1 / 2) 1 (P₀.map fun ω => ω 0) ν)) ∧
        Tendsto (fun t => Real.log (x t).2 / t) atTop
          (𝓝 (randomSwitchingRate (1 / 2) 1 (P₀.map fun ω => ω 0) ν)) ∧
        Tendsto (fun t => (Real.log (x t).1 - Real.log (x t).2) / t) atTop (𝓝 0) := by
  obtain ⟨ν, hν, -, hgrowth⟩ := tendsto_log_div_randomSwitchingRate (ε := 1 / 2) (m := 1)
    (by norm_num) (by norm_num) one_pos hyps.1 hyps.2.1 hyps.2.2.1 hyps.2.2.2.1 hyps.2.2.2.2.1
    hyps.2.2.2.2.2
  refine ⟨ν, hν, ?_⟩
  filter_upwards [hgrowth (1, 2) one_pos two_pos] with ω hω x hx hx0
  obtain ⟨h1, h2⟩ := hω.2 x hx hx0
  refine ⟨h1, h2, ?_⟩
  simpa [sub_div] using h1.sub h2

end DomainsTest.Biology.Ecology.TwoPatchRandomInflationTendstoLogDivRandomSwitchingRate
