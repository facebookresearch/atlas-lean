/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CumulativeHazardPrevalence
import MathlibExt.Probability.Reliability.HazardRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests of the cumulative hazard model of infection prevalence by age: the formula for a
constant hazard and its inversion, a hazard with a stretch of zero hazard (positive on part of the
calendar interval, yet with a plateau in age), a negative hazard (which breaks monotonicity), the
annual risk of infection, a population prevalence over single-year age groups, and an instance of
the probability model built from an exponential clock. -/

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.CumulativeHazardPrevalence

namespace DomainsTest.Biology.Epidemiology.CumulativeHazardPrevalence

/-! A constant hazard of `1 / 50` per year: a child of age `10` has been infected with probability
`1 - e^{-1/5}`, and the inversion recovers the hazard from that probability. -/

example (T : ℝ) : probEverInfected (fun _ => 1 / 50) 10 T = 1 - Real.exp (-(1 / 5)) := by
  rw [(constant_hazard (c := 1 / 50) (by norm_num) fun _ _ => rfl).1]
  norm_num

example (T : ℝ) :
    -Real.log (1 - probEverInfected (fun _ => 1 / 50) 10 T) / 10 = 1 / 50 :=
  ((constant_hazard (c := 1 / 50) (by norm_num) fun _ _ => rfl).2 (by norm_num)).symm

-- At birth nobody has been infected, whatever the hazard.
example (T : ℝ) : probEverInfected (fun _ => 3) 0 T = 0 := probEverInfected_zero T

-- With no hazard nobody is ever infected.
example (a T : ℝ) (ha : 0 ≤ a) : probEverInfected (fun _ => 0) a T = 0 := by
  rw [(constant_hazard (c := 0) ha fun _ _ => rfl).1]
  simp

/-! A hazard `1` after calendar time `2` and `0` before it, seen at time `T = 3`: it is positive on
part of the calendar interval `[0, 3]` of the ages `[0, 3]`, so `P(·, 3)` rises from age `0` to age
`1` but has a plateau from age `1` on: positivity of the hazard on part of the interval is not
enough for `P(·, 3)` to be strictly increasing on `[0, 3]`. -/

-- The hazard `1` after calendar time `2`, `0` up to it.
noncomputable def lateHazard : ℝ → ℝ := (Ioi (2 : ℝ)).indicator fun _ => 1

theorem lateHazard_nonneg (u : ℝ) : 0 ≤ lateHazard u :=
  indicator_nonneg (fun _ _ => zero_le_one) u

theorem locallyIntegrable_lateHazard : LocallyIntegrable lateHazard :=
  (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi

example : probEverInfected lateHazard 0 3 < probEverInfected lateHazard 1 3 := by
  rw [((age_monotonicity lateHazard_nonneg locallyIntegrable_lateHazard 3).2.1 0 1)]
  have h : ∫ u in (3 : ℝ) - 1..3 - 0, lateHazard u = ∫ _ in (3 : ℝ) - 1..3 - 0, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le (by norm_num)] at hu
    exact indicator_of_mem (show u ∈ Ioi (2 : ℝ) by simp only [mem_Ioi]; linarith [hu.1]) _
  rw [h, intervalIntegral.integral_const]
  norm_num

theorem lateHazard_plateau : probEverInfected lateHazard 1 3 = probEverInfected lateHazard 2 3 := by
  refine ((age_monotonicity lateHazard_nonneg locallyIntegrable_lateHazard 3).2.2.1 1 2
    (by norm_num)).2 ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
      fun u hu => ?_))
  exact indicator_of_notMem (show u ∉ Ioi (2 : ℝ) by simp only [mem_Ioi, not_lt]; linarith [hu.2])
    _

-- The hazard is positive at calendar time `5 / 2`, inside `[3 - 3, 3 - 0]`, and yet `P(·, 3)` is
-- not strictly increasing on the ages `[0, 3]`.
example : 0 < lateHazard (5 / 2) ∧
    ¬ StrictMonoOn (fun a => probEverInfected lateHazard a 3) (Icc 0 3) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [lateHazard, indicator_of_mem (show (5 / 2 : ℝ) ∈ Ioi 2 by norm_num)]
    norm_num
  · have := h (show (1 : ℝ) ∈ Icc 0 3 by norm_num) (show (2 : ℝ) ∈ Icc 0 3 by norm_num)
      (by norm_num)
    exact this.ne lateHazard_plateau

-- A negative hazard breaks monotonicity: then `P(1, T) = 1 - e < 0 = P(0, T)`.
example (T : ℝ) : ¬ Monotone fun a => probEverInfected (fun _ => -1) a T := by
  intro h
  have h01 := h (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [probEverInfected_zero,
    (constant_hazard (c := -1) (a := 1) (T := T) (by norm_num) fun _ _ => rfl).1] at h01
  rw [show -(-1 * (1 : ℝ)) = 1 by norm_num] at h01
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]

/-! The annual risk of infection in a year of constant hazard `1 / 10` is `1 - e^{-1/10}`, between
`1 / 10 - 1 / 200` and `1 / 10`. -/

example (u : ℝ) :
    1 - Real.exp (-∫ v in u..u + 1, (fun _ => (1 : ℝ) / 10) v) = 1 - Real.exp (-(1 / 10)) :=
  (annual_risk (locallyIntegrable_const _) u).2.1 _ fun _ _ => rfl

example :
    1 / 10 - 1 / 200 ≤ 1 - Real.exp (-(1 / 10)) ∧ 1 - Real.exp (-(1 / 10)) ≤ (1 : ℝ) / 10 := by
  have h := (annual_risk (hazard := fun _ => (0 : ℝ)) (locallyIntegrable_const _) 0).2.2.1 (1 / 10)
    (by norm_num)
  norm_num at h ⊢
  exact h

/-! Three single-year age groups `0`, `1` and `2`, with `10`, `20` and `30` people, under a
constant hazard `1`: the population prevalence is a proportion. -/

example :
    0 ≤ (∑ a ∈ ({0, 1, 2} : Finset ℝ), probEverInfected (fun _ => 1) a 0 * (10 + 10 * a)) /
        ∑ a ∈ ({0, 1, 2} : Finset ℝ), (10 + 10 * a) ∧
      (∑ a ∈ ({0, 1, 2} : Finset ℝ), probEverInfected (fun _ => 1) a 0 * (10 + 10 * a)) /
        ∑ a ∈ ({0, 1, 2} : Finset ℝ), (10 + 10 * a) < 1 := by
  refine (population_prevalence (fun _ => zero_le_one) (locallyIntegrable_const 1)
    (fun a _ => 10 + 10 * a) 0).2 _ (fun a ha => ?_) (by norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> norm_num

/-! The probability model is not vacuous: with the constant hazard `1` from birth at time `0`, an
infection time built from an exponential clock, and a person who surely is alive at `T = 1`
(leaving at time `2`), the probability of infection by `T` is `P(1, 1) = 1 - e^{-1}`. -/

example : ∃ τ : ℝ → ℝ, Measurable τ ∧ (expMeasure 1).real {E | τ E ≤ 1} = 1 - Real.exp (-1) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  obtain ⟨τ, hτ, hhaz⟩ := exists_measurable_hazard (hazard := fun _ => 1) (b := 1 - 1) (T := 1)
    (by norm_num) (fun _ _ => zero_le_one) intervalIntegrable_const
  refine ⟨τ, hτ, ?_⟩
  have h := (prob_infected (D := fun _ => (2 : ℝ)) hτ measurable_const
    (indepFun_const_right τ 2) (locallyIntegrable_const 1) (a := 1) (T := 1) zero_le_one hhaz
    (by simp)).2.1
  simp only [show (1 : ℝ) < 2 by norm_num, ofPred_true, cond_univ] at h
  rw [h, (constant_hazard (c := 1) zero_le_one fun _ _ => rfl).1, one_mul]

end DomainsTest.Biology.Epidemiology.CumulativeHazardPrevalence
