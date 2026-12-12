/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# A two-stage population with impulsive carrying capacity

The continuous state records the aquatic stage and adult females, in that order. Only the
carrying capacity jumps at a pulse. The capacity is represented by its exact between-pulse
flow and a recurrence for its values just after the pulses.

Source: Y. Dumont and J. Thuilliez, *Human behaviors: A threat to mosquito control?*,
Mathematical Biosciences 281 (2016), 9–23, §§2–3.1, equations for the two-stage and impulsive
systems; arXiv:1510.06796.
-/

noncomputable section

open Set

namespace Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

/-- Rates for the aquatic and adult-female compartments. -/
public structure Rates where
  /-- Fraction of recruits that are female. -/
  femaleFraction : ℝ
  /-- Aquatic recruits per adult female per unit time, before density limitation. -/
  eggRate : ℝ
  /-- Maturation rate from the aquatic compartment. -/
  maturation : ℝ
  /-- Mortality in the aquatic compartment. -/
  aquaticMortality : ℝ
  /-- Mortality in the adult-female compartment. -/
  adultMortality : ℝ

/-- The sex ratio is a fraction, egg output is nonnegative, and maturation and both mortalities
are positive. -/
@[expose] public def Rates.Admissible (p : Rates) : Prop :=
  p.femaleFraction ∈ Icc 0 1 ∧ 0 ≤ p.eggRate ∧ 0 < p.maturation ∧
    0 < p.aquaticMortality ∧ 0 < p.adultMortality

/-- Basic offspring number in the absence of density limitation. -/
@[expose] public def Rates.offspringNumber (p : Rates) : ℝ :=
  p.maturation * (p.femaleFraction * p.eggRate) /
    ((p.maturation + p.aquaticMortality) * p.adultMortality)

/-- The two-stage vector field at a given aquatic carrying capacity. -/
@[expose] public def Rates.velocity (p : Rates) (capacity : ℝ) (state : ℝ × ℝ) : ℝ × ℝ :=
  (p.femaleFraction * p.eggRate * state.2 * (1 - state.1 / capacity) -
      (p.maturation + p.aquaticMortality) * state.1,
    p.maturation * state.1 - p.adultMortality * state.2)

/-- Admissible population rectangle for a carrying-capacity bound. -/
@[expose] public def Rates.populationBox (p : Rates) (capacityBound : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 capacityBound ×ˢ Icc 0 (p.maturation / p.adultMortality * capacityBound)

/-- A continuous population path on nonnegative time, satisfying the two-stage equations at
all regular times. At zero the derivative is taken from the right. Pulse times may be excluded
from `regularTimes`, but continuity still holds there. -/
@[expose] public def Rates.IsTrajectory (p : Rates) (capacity : ℝ → ℝ) (regularTimes : Set ℝ)
    (state : ℝ → ℝ × ℝ) : Prop :=
  ContinuousOn state (Ici 0) ∧
    ∀ t ∈ regularTimes, 0 ≤ t →
      HasDerivWithinAt state (p.velocity (capacity t) (state t)) (Ici 0) t

/-- Parameters for regrowth toward a fixed maximum and equally spaced removal pulses. -/
public structure PulseSchedule where
  /-- The interval between pulses. -/
  period : ℝ
  /-- The regrowth rate between pulses. -/
  regrowthRate : ℝ
  /-- The carrying capacity approached in the absence of removal. -/
  maxCapacity : ℝ

/-- The duration, regrowth rate, and maximum capacity are all positive. -/
@[expose] public def PulseSchedule.Admissible (s : PulseSchedule) : Prop :=
  0 < s.period ∧ 0 < s.regrowthRate ∧ 0 < s.maxCapacity

/-- The solution of linear regrowth for the elapsed time `elapsed` since the last pulse. -/
@[expose] public def PulseSchedule.regrow (s : PulseSchedule) (initial elapsed : ℝ) : ℝ :=
  s.maxCapacity + (initial - s.maxCapacity) * Real.exp (-(s.regrowthRate * elapsed))

/-- Capacity just after pulse `n`. `initial` is already the right-hand value at time zero.
The first entry `removal 0` applies at time `period`, and `removal n` applies at
`(n + 1) * period`. -/
@[expose] public def PulseSchedule.postPulse (s : PulseSchedule) (removal : ℕ → ℝ) (initial : ℝ) :
    ℕ → ℝ
  | 0 => initial
  | n + 1 => (1 - removal n) * s.regrow (s.postPulse removal initial n) s.period

/-- Right-continuous capacity on nonnegative time, obtained by regrowing from the most recent
post-pulse value. -/
@[expose] public def PulseSchedule.capacity (s : PulseSchedule) (removal : ℕ → ℝ)
    (initial t : ℝ) : ℝ :=
  let n := ⌊t / s.period⌋₊
  s.regrow (s.postPulse removal initial n) (t - (n : ℝ) * s.period)

/-- At each pulse time, capacity is the value just after removal. -/
public theorem PulseSchedule.capacity_at_pulse (s : PulseSchedule) (hperiod : s.period ≠ 0)
    (removal : ℕ → ℝ) (initial : ℝ) (n : ℕ) :
    s.capacity removal initial ((n : ℝ) * s.period) = s.postPulse removal initial n := by
  simp [PulseSchedule.capacity, PulseSchedule.regrow, hperiod]

/-- An exactly periodic capacity on nonnegative time with a nonzero pre-pulse value must have
constant removed fractions. This concerns the actual capacity, not a limiting periodic orbit. -/
public theorem PulseSchedule.removal_eq_of_periodic_capacity (s : PulseSchedule)
    (hperiod : 0 < s.period) (removal : ℕ → ℝ) (initial : ℝ)
    (hregrow : s.regrow initial s.period ≠ 0)
    (hperiodic : ∀ t ≥ 0, s.capacity removal initial (t + s.period) = s.capacity removal initial t)
    (n : ℕ) : removal n = removal 0 := by
  have hpost (i : ℕ) : s.postPulse removal initial i = initial := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← s.capacity_at_pulse hperiod.ne' removal initial (i + 1), Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, hperiodic _ (mul_nonneg (Nat.cast_nonneg i) hperiod.le),
        s.capacity_at_pulse hperiod.ne', ih]
  have hstep (i : ℕ) : (1 - removal i) * s.regrow initial s.period = initial := by
    simpa only [PulseSchedule.postPulse, hpost i] using hpost (i + 1)
  have heq := mul_right_cancel₀ hregrow ((hstep n).trans (hstep 0).symm)
  exact sub_right_inj.mp heq

/-- The closed-form limiting capacity for a constant fraction `fraction` removed at each
pulse. Integer floor extends the periodic expression to all real times. -/
@[expose] public def PulseSchedule.periodicCapacity (s : PulseSchedule) (fraction t : ℝ) : ℝ :=
  let elapsed := t - (⌊t / s.period⌋ : ℤ) * s.period
  (1 - fraction * Real.exp (-(s.regrowthRate * elapsed)) /
    (1 - (1 - fraction) * Real.exp (-(s.regrowthRate * s.period)))) * s.maxCapacity

/-- The sufficient persistence bound of Dumont and Thuilliez, Proposition 4, first bullet.
The removal fraction is the limiting fraction at a pulse. -/
@[expose] public def PulseSchedule.persistenceBound (s : PulseSchedule) (p : Rates)
    (fraction : ℝ) : ℝ :=
  let c := s.regrowthRate * fraction / (1 - Real.exp (-(s.regrowthRate * s.period)))
  (1 + p.adultMortality / p.maturation * (c / (1 - fraction))) *
    (1 + 1 / (p.maturation + p.aquaticMortality) * (c / (1 - fraction)))

end Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
