/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Finite particle systems driven by marked Poisson clocks

Each site receives independent exponential interarrival times and independent uniform marks.
At a ring, the mark selects a single-site update from disjoint half-open intervals computed
from the current configuration. The finite generator has a negative row-sum diagonal.

Reference: J. M. Swart, *A Course in Interacting Particle Systems*, §2.3, Proposition 2.5;
T. M. Liggett, *Interacting Particle Systems*, Springer, 1985.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace ProbabilityTheory.FiniteParticleSystem

variable {Site State : Type*}

/-- The input arrays of holding-time increments and marks, indexed by site and ring number. -/
abbrev ClockInput (Site : Type*) := Site → ℕ → ℝ × ℝ

/-- The independent, rate-`c` marked clock law, using the uniform measure on `[0, 1)` for marks.
Each site's independent exponential increments give its Poisson ring times. -/
noncomputable def clockLaw (Site : Type*) (c : ℝ) (hc : 0 < c) : Measure (ClockInput Site) := by
  letI : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  letI : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  exact Measure.infinitePi fun _ : Site =>
    Measure.infinitePi fun _ : ℕ => (expMeasure c).prod (volume.restrict (Set.Ico (0 : ℝ) 1))

/-- Time of ring number `n` at site `x`, with index zero denoting the first ring. -/
def ringTime (ω : ClockInput Site) (x : Site) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), (ω x j).1

section Generator

variable [Fintype Site] [DecidableEq Site] [Fintype State] [DecidableEq State]

/-- The finite generator of a single-site update family. The diagonal ignores self-update
rates, regardless of the values supplied for them. -/
def rateMatrix (rate : Site → (Site → State) → State → ℝ) :
    Matrix (Site → State) (Site → State) ℝ := fun η ξ =>
  if η = ξ then -(∑ x, ∑ s ∈ univ.erase (η x), rate x η s)
  else ∑ x, ∑ s ∈ univ.erase (η x), if Function.update η x s = ξ then rate x η s else 0

end Generator

section ClockUpdate

variable [DecidableEq Site] [Fintype State] [LinearOrder State]

/-- The left endpoint for target `s` is the sum of the lengths for earlier targets, excluding
the current local state. The order on states only fixes the ordering of the intervals. -/
noncomputable def lowerEndpoint (rate : Site → (Site → State) → State → ℝ) (c : ℝ)
    (x : Site) (η : Site → State) (s : State) : ℝ :=
  ∑ u ∈ (univ.erase (η x)).filter (· < s), rate x η u / c

/-- The ring at site `x` accepts target `s` when it is a different state and its interval
contains the mark. A zero-length interval never accepts its endpoint. -/
def Accepts (rate : Site → (Site → State) → State → ℝ) (c : ℝ)
    (x : Site) (η : Site → State) (s : State) (mark : ℝ) : Prop :=
  s ≠ η x ∧ lowerEndpoint rate c x η s ≤ mark ∧
    mark < lowerEndpoint rate c x η s + rate x η s / c

open Classical in
/-- Apply the accepted single-site update, or leave the configuration unchanged if there is no
accepted target. For nonnegative rates the intervals are disjoint, so the target is unique. -/
noncomputable def updateAt (rate : Site → (Site → State) → State → ℝ) (c : ℝ)
    (x : Site) (η : Site → State) (mark : ℝ) : Site → State :=
  if h : ∃ s, Accepts rate c x η s mark then Function.update η x (Classical.choose h)
  else η

/-- A finite list of all rings strictly after time zero and at or before `t`, in strictly
increasing time order. This excludes ties and represents each included ring exactly once. -/
def RingsThrough (ω : ClockInput Site) (t : ℝ≥0) (rings : List (Site × ℕ)) : Prop :=
  rings.Pairwise (fun a b => ringTime ω a.1 a.2 < ringTime ω b.1 b.2) ∧
    ∀ a : Site × ℕ, a ∈ rings ↔ 0 < ringTime ω a.1 a.2 ∧ ringTime ω a.1 a.2 ≤ (t : ℝ)

/-- Process a finite ring list in its given order, selecting each update using the configuration
left by the preceding ring. -/
noncomputable def runRings (rate : Site → (Site → State) → State → ℝ) (c : ℝ)
    (ω : ClockInput Site) (η₀ : Site → State) (rings : List (Site × ℕ)) : Site → State :=
  rings.foldl (fun η a => updateAt rate c a.1 η (ω a.1 a.2).2) η₀

end ClockUpdate

end ProbabilityTheory.FiniteParticleSystem
