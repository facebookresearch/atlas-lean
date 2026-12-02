/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OvipositionRate
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for the oviposition rate from the gonotrophic cycle

Concrete values of `eggsLaid`, including the boundary cases of a female that dies exactly at the
end of a cycle, before the first cycle ends, and the value `0` that `Set.ncard` gives when
`δ = 0`; `ovipositionRate` for a lifespan fixed at one age; and non-vacuity witnesses for
`oviposition_rate_of_gonotrophic_cycle`: the rate `ε / (exp 1 - 1)` for unit death rate and
cycle length, the limit `30 = 90 / 3` as the death rate tends to `0`, the rate `0` with no eggs,
the bound with explicit batch sizes, the strict decrease in the death rate, and the maximal rate
`26.9 < βmax < 27` for `εmax = 93.6` eggs, `δ = 3` days and `μ = 0.096` per day.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Epidemiology.OvipositionRate

namespace DomainsTest.Biology.Epidemiology.OvipositionRate

/-! ### Eggs laid by one female -/

private theorem floor_seven_thirds : ⌊(7 : ℝ) / 3⌋₊ = 2 :=
  (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩

private theorem floor_six_thirds : ⌊(6 : ℝ) / 3⌋₊ = 2 :=
  (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩

private theorem floor_two_thirds : ⌊(2 : ℝ) / 3⌋₊ = 0 :=
  (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩

-- Dying at age `7` with a cycle of `3` days, a female completes the cycles that end at `3` and
-- `6`: with `10` eggs a batch, she lays `20` eggs.
example : eggsLaid 10 3 7 = 20 := by
  rw [eggsLaid_eq_mul_floor 10 three_pos, floor_seven_thirds]
  norm_num

-- Dying at age `6`, at the end of her second cycle, she still lays its batch.
example : eggsLaid 10 3 6 = 20 := by
  rw [eggsLaid_eq_mul_floor 10 three_pos, floor_six_thirds]
  norm_num

-- Dying at age `2`, before her first cycle ends, she lays no eggs.
example : eggsLaid 10 3 2 = 0 := by
  rw [eggsLaid_eq_mul_floor 10 three_pos, floor_two_thirds]
  norm_num

-- With `δ = 0` every `j ≥ 1` satisfies `j * δ ≤ L` for `L = 5`: the set is infinite, and
-- `Set.ncard` counts it as `0`, as the docstring of `eggsLaid` says.
example : eggsLaid 10 0 5 = 0 := by
  have h : {j : ℕ | 1 ≤ j ∧ (j : ℝ) * 0 ≤ 5}.Infinite := by
    have heq : {j : ℕ | 1 ≤ j ∧ (j : ℝ) * 0 ≤ 5} = Set.Ici 1 := by
      ext j
      simp [Set.mem_Ici]
    rw [heq]
    exact Set.Ici_infinite 1
  rw [eggsLaid, h.ncard]
  norm_num

/-! ### The oviposition rate for a fixed lifespan -/

-- A lifespan fixed at `7` days, with `10` eggs at each `3`-day cycle: `20` eggs over `7` days.
example : ovipositionRate 10 3 (Measure.dirac 7) = 20 / 7 := by
  rw [ovipositionRate, integral_dirac, integral_dirac, eggsLaid_eq_mul_floor 10 three_pos,
    floor_seven_thirds]
  norm_num

/-! ### The exponential lifespan -/

-- With unit death rate and unit cycle length the rate is `ε / (exp 1 - 1)`, the expected
-- lifetime egg output is the sum of `ε * exp (-1) ^ (j + 1)`, and the age `j` is reached with
-- probability `exp (-1) ^ j`.
example (ε : ℝ) :
    ovipositionRate ε 1 (expMeasure 1) = ε / (Real.exp 1 - 1) ∧
      HasSum (fun j : ℕ => ε * Real.exp (-1) ^ (j + 1)) (∫ L, eggsLaid ε 1 L ∂expMeasure 1) ∧
      ∀ j : ℕ, (expMeasure 1).real {L | (j : ℝ) ≤ L} = Real.exp (-1) ^ j := by
  have h := oviposition_rate_of_gonotrophic_cycle one_pos one_pos ε ε
  simp only [mul_one] at h
  exact ⟨h.2.2.2.2.2.1, h.2.1, h.1⟩

-- With `90` eggs a batch and a cycle of `3` days, the rate tends to one batch per cycle, `30` eggs
-- a day, as the death rate tends to `0`.
example : Tendsto (fun m => ovipositionRate 90 3 (expMeasure m)) (𝓝[>] 0) (𝓝 30) := by
  have h := (oviposition_rate_of_gonotrophic_cycle (μ := 1) one_pos three_pos 90 90).2.2.2.2.2
  have hlim := h.2.2.2.2.2.1
  norm_num at hlim
  exact hlim

-- With no eggs the rate is `0` at every death rate, the degenerate case of the monotonicity.
example (μ : ℝ) (hμ : 0 < μ) : ovipositionRate 0 3 (expMeasure μ) = 0 := by
  rw [(oviposition_rate_of_gonotrophic_cycle hμ three_pos 0 0).2.2.2.2.2.1]
  simp

-- Batches of `70` and `90` eggs: the smaller batch gives the strictly smaller rate.
example :
    ovipositionRate 70 3 (expMeasure (1 / 10)) < ovipositionRate 90 3 (expMeasure (1 / 10)) := by
  have h := oviposition_rate_of_gonotrophic_cycle (μ := 1 / 10) (by norm_num) three_pos 70 90
  exact h.2.2.2.2.2.2.2.2.2.1 (by norm_num)

-- A death rate of `1 / 5` per day gives a strictly smaller rate than `1 / 10` per day.
example :
    ovipositionRate 90 3 (expMeasure (1 / 5)) < ovipositionRate 90 3 (expMeasure (1 / 10)) := by
  have h := oviposition_rate_of_gonotrophic_cycle (μ := 1 / 10) (by norm_num) three_pos 90 90
  exact h.2.2.2.2.2.2.2.2.2.2.2.2 (by norm_num) (show (1 / 10 : ℝ) ∈ Ioi 0 by norm_num)
    (show (1 / 5 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)

-- `e ^ 0.288` lies between `1.3334` and `1.3339`, from its Taylor polynomial of degree three.
private theorem exp_288_mem : 1.3334 < Real.exp 0.288 ∧ Real.exp 0.288 < 1.3339 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg (x := 0.288) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := Real.exp_bound' (x := 0.288) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

-- The values of White et al. (2011), Table 1, `εmax = 93.6` eggs, `δ = 3` days and the posterior
-- median `μ = 0.096` per day, give `26.9 < βmax < 27` eggs per female per day.
example :
    26.9 < ovipositionRate 93.6 3 (expMeasure 0.096) ∧
      ovipositionRate 93.6 3 (expMeasure 0.096) < 27 := by
  have h := oviposition_rate_of_gonotrophic_cycle (μ := 0.096) (by norm_num) three_pos 93.6 93.6
  rw [h.2.2.2.2.2.1, show (0.096 : ℝ) * 3 = 0.288 by norm_num]
  obtain ⟨h1, h2⟩ := exp_288_mem
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

end DomainsTest.Biology.Epidemiology.OvipositionRate
