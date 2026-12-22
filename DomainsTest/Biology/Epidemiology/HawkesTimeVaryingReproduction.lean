/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests of the Hawkes process with a time-varying reproduction number, for the exogenous rate
`μ = 1`, the reproduction number `R(t) = 2` before time `1` and `1 / 2` from time `1` on, and the
uniform delay density on `(0, 1]`, with two events at times `1 / 4` and `1 / 2`: the conditional
intensity before, between and after the events and beyond the support of the delay density, the
triggering probabilities and their sum, the histogram reproduction number, and one EM update. -/

open MeasureTheory Set
open scoped NNReal ENNReal
open Domains.Biology.Epidemiology.HawkesTimeVaryingReproduction

namespace DomainsTest.Biology.Epidemiology.HawkesTimeVaryingReproduction

/-- The uniform delay density on `(0, 1]`. -/
noncomputable def uniformDelay (s : ℝ) : ℝ≥0 :=
  (Ioc 0 1).indicator 1 s

/-- `μ = 1`, `R(t) = 2` for `t < 1` and `1 / 2` otherwise, and the uniform delay density. -/
noncomputable def params : Parameters where
  μ := 1
  R t := if t < 1 then 2 else 1 / 2
  w := uniformDelay
  measurable_R := Measurable.ite measurableSet_Iio measurable_const measurable_const
  measurable_w := measurable_one.indicator measurableSet_Ioc
  lintegral_w := by
    simp_rw [uniformDelay, ENNReal.coe_indicator, Pi.one_apply, ENNReal.coe_one]
    rw [setLIntegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
      Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- Two events, at times `1 / 4` and `1 / 2`. -/
noncomputable def events : Fin 2 → ℝ := ![1 / 4, 1 / 2]

theorem uniformDelay_of_mem {s : ℝ} (h : s ∈ Ioc 0 1) : uniformDelay s = 1 := by
  simp [uniformDelay, indicator_of_mem h]

theorem uniformDelay_of_notMem {s : ℝ} (h : s ∉ Ioc 0 1) : uniformDelay s = 0 := by
  simp [uniformDelay, indicator_of_notMem h]

theorem strictMono_events : StrictMono events := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  norm_num [events]

-- The two events form a configuration of the window `[0, 1)`.
example : IsConfiguration 1 events := by
  refine ⟨strictMono_events, fun k => ?_⟩
  fin_cases k <;> norm_num [events]

/-! The conditional intensity. -/

-- Before any event, only exogenous cases: `λ(1 / 8) = μ = 1`.
example : params.intensity events (1 / 8) = 1 := by
  norm_num [Parameters.intensity, params, events]

-- At the second event, only the first one excites: `λ(1 / 2) = 1 + 2 · w(1 / 4) = 3`.
example : params.intensity events (1 / 2) = 3 := by
  simp only [Parameters.intensity, params, events, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [uniformDelay_of_mem (by norm_num)]
  norm_num

-- After both events: `λ(3 / 4) = 1 + 2 · w(1 / 2) + 2 · w(1 / 4) = 5`.
example : params.intensity events (3 / 4) = 5 := by
  simp only [Parameters.intensity, params, events, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [uniformDelay_of_mem (by norm_num), uniformDelay_of_mem (by norm_num)]
  norm_num

-- Once both delays exceed the support `(0, 1]` of `w`, the intensity is back to `μ`.
example : params.intensity events 2 = 1 := by
  simp only [Parameters.intensity, params, events, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [uniformDelay_of_notMem (by norm_num), uniformDelay_of_notMem (by norm_num)]
  norm_num

/-! The triggering probabilities. -/

theorem intensity_events_zero : params.intensity events (events 0) = 1 := by
  norm_num [Parameters.intensity, params, events]

theorem intensity_events_one : params.intensity events (events 1) = 3 := by
  simp only [Parameters.intensity, params, events, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [uniformDelay_of_mem (by norm_num)]
  norm_num

-- The first event is exogenous: `p₀₀ = μ / λ(1 / 4) = 1`.
example : params.backgroundProb events 0 = 1 := by
  rw [Parameters.backgroundProb, intensity_events_zero]
  simp [params]

-- The second event was caused by the first with probability `2 / 3`.
example : params.triggerProb events 1 0 = 2 / 3 := by
  rw [Parameters.triggerProb, ite_eq_left (by decide), intensity_events_one]
  simp only [params, events, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [uniformDelay_of_mem (by norm_num)]
  norm_num

-- ... and is exogenous with probability `1 / 3`.
example : params.backgroundProb events 1 = 1 / 3 := by
  rw [Parameters.backgroundProb, intensity_events_one]
  simp [params]

-- No event is caused by itself or by a later event.
example : params.triggerProb events 0 1 = 0 := by
  simp [Parameters.triggerProb]

-- The probabilities of the causes of the second event add up to one.
example : params.backgroundProb events 1 + ∑ j, params.triggerProb events 1 j = 1 :=
  params.backgroundProb_add_sum_triggerProb strictMono_events 1 (by
    rw [intensity_events_one]; norm_num)

/-! The expected number of direct offspring: `∫_{1/4}^∞ R(1/4) w(t - 1/4) dt = R(1/4) = 2`. -/

example : ∫⁻ t in Ioi (1 / 4 : ℝ), (params.offspringIntensity (1 / 4) t : ℝ≥0∞) = 2 := by
  rw [params.lintegral_offspringIntensity]
  norm_num [params]

/-- With the uniform delay density, an event at `s` has `R(s) (T - s)` direct offspring expected in
`(s, T)` when `0 ≤ T - s ≤ 1`. -/
theorem offspringMass_uniform {T s : ℝ} (h1 : T - s ≤ 1) :
    params.offspringMass T s = params.R s * ENNReal.ofReal (T - s) := by
  rw [params.offspringMass_eq]
  congr 1
  simp only [params, uniformDelay, ENNReal.coe_indicator, Pi.one_apply, ENNReal.coe_one]
  rw [setLIntegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
    Set.inter_eq_right.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right h1)), Real.volume_Ioo,
    sub_zero]

/-! The compensator and the joint densities. -/

-- On `[0, 1)`: `∫₀¹ λ = μ · 1 + R(1/4) (1 - 1/4) + R(1/2) (1 - 1/2) = 1 + 3/2 + 1 = 7/2`.
example : params.compensator 1 events = ENNReal.ofReal (7 / 2) := by
  have h0 : ∀ j, 0 ≤ events j := fun j => by fin_cases j <;> norm_num [events]
  rw [params.compensator_eq 1 h0, Fin.sum_univ_two,
    offspringMass_uniform (by norm_num [events]), offspringMass_uniform (by norm_num [events])]
  simp only [params, events, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.volume_Ico]
  norm_num
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- No event at all. -/
noncomputable def noEvents : Fin 0 → ℝ := ![]

theorem isConfiguration_noEvents (T : ℝ) : IsConfiguration T noEvents :=
  ⟨fun a => a.elim0, fun k => k.elim0⟩

-- The probability of no event in `[0, 2)` is `exp(-μ · 2) = exp(-2)`.
example : params.windowDensity 2 noEvents = ENNReal.ofReal (Real.exp (-2)) := by
  rw [Parameters.windowDensity, ite_eq_left (isConfiguration_noEvents 2)]
  simp [Parameters.compensator, Parameters.intensity, params, Real.volume_Ico]

-- The branching description gives the empty configuration, with its one genealogy, the same
-- density.
example (g : Genealogy 0) :
    params.branchingDensity 2 noEvents g = ENNReal.ofReal (Real.exp (-2)) := by
  rw [Parameters.branchingDensity, ite_eq_left (isConfiguration_noEvents 2)]
  simp [params, Real.volume_Ico]

-- Events out of order form no configuration, so they have density zero.
example : params.windowDensity 1 ![1 / 2, 1 / 4] = 0 := by
  rw [Parameters.windowDensity, ite_eq_right]
  intro h
  have := h.1 (show (0 : Fin 2) < 1 by decide)
  norm_num at this

/-! A genealogy of the two events: the first is exogenous and caused the second. -/

/-- The first event is exogenous; the second was caused by the first. -/
def chain : Genealogy 2 := fun k => if h : (k : ℕ) = 1 then some ⟨0, by omega⟩ else none

example : chain.cause 0 = none := by decide

example : chain.cause 1 = some 0 := by decide

/-! The histogram reproduction number over `[0, 1)` and `[1, 2)`, and one EM update. -/

/-- The breakpoints `0 < 1 < 2`. -/
noncomputable def discretization : Discretization 2 where
  breakpoint := ![0, 1, 2]
  strictMono_breakpoint := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num

-- `R(t) = 2 · 1{t ∈ [0, 1)} + (1 / 2) · 1{t ∈ [1, 2)}` agrees with `params.R` on `[0, 2)`.
example : histogram discretization ![2, 1 / 2] (1 / 2) = 2 := by
  simp [histogram, Discretization.interval, discretization, Fin.sum_univ_two, indicator]
  norm_num

example : histogram discretization ![2, 1 / 2] (3 / 2) = 1 / 2 := by
  simp [histogram, Discretization.interval, discretization, Fin.sum_univ_two, indicator]
  norm_num

-- Outside `[0, 2)` the histogram vanishes.
example : histogram discretization ![2, 1 / 2] 3 = 0 := by
  simp [histogram, Discretization.interval, discretization, Fin.sum_univ_two, indicator]
  norm_num

-- Both events lie in `[0, 1)`; the first has `2 / 3` expected offspring and the second none, so
-- the EM update of `[0, 1)` is their average `1 / 3`.
example : params.emUpdate discretization events 0 = 1 / 3 := by
  classical
  have hcount : discretization.eventCount events 0 = 2 := by
    rw [Discretization.eventCount, Finset.filter_true_of_mem fun j _ => ?_, Finset.card_univ,
      Fintype.card_fin]
    fin_cases j <;> norm_num [Discretization.interval, discretization, events]
  rw [params.emUpdate_eq discretization strictMono_events, hcount]
  have hfilter : (Finset.univ.filter fun j => events j ∈ discretization.interval 0) =
      Finset.univ := Finset.filter_true_of_mem fun j _ => by
    fin_cases j <;> norm_num [Discretization.interval, discretization, events]
  rw [hfilter]
  simp only [Parameters.expectedOffspring, Fin.sum_univ_two]
  have h10 : params.triggerProb events 1 0 = 2 / 3 := by
    rw [Parameters.triggerProb, ite_eq_left (by decide), intensity_events_one]
    simp only [params, events, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [uniformDelay_of_mem (by norm_num)]
    norm_num
  have h00 : params.triggerProb events 0 0 = 0 := by simp [Parameters.triggerProb]
  have h01 : params.triggerProb events 0 1 = 0 := by simp [Parameters.triggerProb]
  have h11 : params.triggerProb events 1 1 = 0 := by simp [Parameters.triggerProb]
  rw [h00, h10, h01, h11]
  norm_num

end DomainsTest.Biology.Epidemiology.HawkesTimeVaryingReproduction
