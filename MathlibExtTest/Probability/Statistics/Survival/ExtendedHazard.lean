/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Survival.ExtendedHazard
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-! Tests of the hazard of a random time in `[0, ∞]`: a time that is never finite has zero hazard
quotients and hazard zero; under the zero measure every quotient is `0`; a fixed event time `1`
has hazard zero at `1 / 2`, quotient `1 / h` at `1` (the interval `[t, t + h)` is closed on the
left) and no event in `[0, 1)` (it is open on the right); in a population where half the
individuals have the event at time `1` and the others never do, the quotient at `1` is `1 / (2h)`;
and every negative time has hazard zero. -/

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.Survival
open scoped ENNReal

namespace MathlibExtTest.Probability.Statistics.Survival.ExtendedHazard

-- An individual who never has the event contributes no events: the quotient vanishes.
example (μ : Measure ℝ) (t h : ℝ) : hazardQuotient μ (fun _ : ℝ => (∞ : ℝ≥0∞)) t h = 0 :=
  hazardQuotient_of_forall_eq_top (fun _ => rfl) t h

-- Its hazard exists and is zero at every time.
example (μ : Measure ℝ) (t : ℝ) : hazard μ (fun _ : ℝ => (∞ : ℝ≥0∞)) t = 0 :=
  (hasHazardAt_zero_of_forall_eq_top (fun _ => rfl) t).hazard_eq

-- Under the zero measure the conditional probability, hence every quotient, is `0`.
example (T : ℝ → ℝ≥0∞) (t h : ℝ) : hazardQuotient (0 : Measure ℝ) T t h = 0 := by
  simp [hazardQuotient, ProbabilityTheory.cond, measureReal_def]

/-! A single individual with event time `1`. -/

/-- The fixed event time `1`. -/
noncomputable def timeOne : Unit → ℝ≥0∞ := fun _ => 1

-- At time `1` the individual is at risk and has the event in `[1, 1 + h)`: the quotient is `1 / h`.
example (h : ℝ) (hh : 0 < h) : hazardQuotient (Measure.dirac ()) timeOne 1 h = 1 / h := by
  have hrisk : {ω : Unit | ENNReal.ofReal 1 ≤ timeOne ω} = Set.univ := by
    ext ω
    simp [timeOne]
  have hevent :
      {ω : Unit | ENNReal.ofReal 1 ≤ timeOne ω ∧ timeOne ω < ENNReal.ofReal (1 + h)} =
        Set.univ := by
    ext ω
    have : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + h) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    simpa [timeOne] using this
  rw [hazardQuotient, hrisk, hevent, cond_univ]
  simp

-- The interval is open on the right: there is no event in `[0, 1)`.
example : hazardQuotient (Measure.dirac ()) timeOne 0 1 = 0 := by
  have hevent :
      {ω : Unit | ENNReal.ofReal 0 ≤ timeOne ω ∧ timeOne ω < ENNReal.ofReal (0 + 1)} = ∅ := by
    ext ω
    simp [timeOne]
  rw [hazardQuotient, hevent]
  simp [measureReal_def]

-- At time `1 / 2` the event is more than `h` away for small `h`: the hazard is `0`.
example : HasHazardAt (Measure.dirac ()) timeOne (1 / 2) 0 := by
  have hmem : Set.Iio (1 / 2 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), hazardQuotient (Measure.dirac ()) timeOne (1 / 2) h = 0 := by
    filter_upwards [hmem] with h hh
    rw [Set.mem_Iio] at hh
    have hevent : {ω : Unit | ENNReal.ofReal (1 / 2) ≤ timeOne ω ∧
        timeOne ω < ENNReal.ofReal (1 / 2 + h)} = ∅ := by
      ext ω
      have : ENNReal.ofReal (1 / 2 + h) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      simp only [timeOne, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      exact fun _ => this
    rw [hazardQuotient, hevent]
    simp [measureReal_def]
  exact tendsto_const_nhds.congr' (hev.mono fun h hh => hh.symm)

-- Every negative time has hazard `0`, here although the event happens at time `1`.
example : hazard (Measure.dirac ()) timeOne (-1) = 0 :=
  (hasHazardAt_zero_of_neg (by norm_num)).hazard_eq

/-! Two equally likely individuals: one has the event at time `1`, the other never does. -/

/-- Event time `1` for `true` and no event for `false`. -/
noncomputable def mixedTime : Bool → ℝ≥0∞ := fun b => if b then 1 else ∞

-- Both are at risk at time `1`, and half of them have the event in `[1, 1 + h)`.
example (h : ℝ) (hh : 0 < h) :
    hazardQuotient (uniformOn (Set.univ : Set Bool)) mixedTime 1 h = 1 / (2 * h) := by
  have hrisk : {b : Bool | ENNReal.ofReal 1 ≤ mixedTime b} = Set.univ := by
    ext b
    cases b <;> simp [mixedTime]
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + h) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hevent :
      {b : Bool | ENNReal.ofReal 1 ≤ mixedTime b ∧ mixedTime b < ENNReal.ofReal (1 + h)} =
        {true} := by
    ext b
    cases b <;> simp [mixedTime, hlt]
  rw [hazardQuotient, hrisk, hevent, cond_univ, measureReal_def,
    uniformOn_univ, Measure.count_singleton]
  simp only [Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_div, ENNReal.toReal_one]
  norm_num
  ring

end MathlibExtTest.Probability.Statistics.Survival.ExtendedHazard
