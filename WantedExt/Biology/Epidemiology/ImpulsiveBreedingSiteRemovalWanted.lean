/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Thresholds for a two-stage population with impulsive carrying capacity

Dumont and Thuilliez, *Human behaviors: A threat to mosquito control?*, Mathematical
Biosciences 281 (2016), 9–23; arXiv:1510.06796, Propositions 1–3 and the persistence bullet
of Proposition 4. The separate extinction bound in Proposition 4 is not stated here.
-/

@[expose] public section

open Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
open Filter Set
open scoped Topology

namespace WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted

/-- Dumont and Thuilliez, §2, Equation (1) and Proposition 1: for positive constant capacity,
solutions from the population rectangle exist on nonnegative time and stay in the rectangle.
If the offspring number is at most one, the zero state is Lyapunov stable relative to that
rectangle and attracts every trajectory from it. If the offspring number is greater than one,
the positive equilibrium given by the paper is Lyapunov stable in the rectangle and attracts
all nonzero initial states there. The zero state is excluded from that basin, as in the proof
of Proposition 1. -/
theorem_wanted fixedCapacity_threshold (p : Rates) (hp : p.Admissible)
    (capacity : ℝ) (hcapacity : 0 < capacity) :
    let box := p.populationBox capacity
    let isPath := p.IsTrajectory (fun _ => capacity) (Ici 0)
    let stable := fun equilibrium : ℝ × ℝ =>
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ state,
        isPath state → state 0 ∈ box → dist (state 0) equilibrium < δ →
          ∀ t ≥ 0, dist (state t) equilibrium < ε
    (∀ initial ∈ box, ∃ state, isPath state ∧ state 0 = initial) ∧
    (∀ state, isPath state → state 0 ∈ box → ∀ t ≥ 0, state t ∈ box) ∧
    (p.offspringNumber ≤ 1 →
      stable 0 ∧ ∀ state, isPath state → state 0 ∈ box → Tendsto state atTop (𝓝 0)) ∧
    (1 < p.offspringNumber →
      let aquatic := (1 - 1 / p.offspringNumber) * capacity
      let equilibrium := (aquatic, p.maturation / p.adultMortality * aquatic)
      equilibrium ∈ box ∧ 0 < equilibrium.1 ∧ 0 < equilibrium.2 ∧
        p.velocity capacity equilibrium = 0 ∧ stable equilibrium ∧
        ∀ state, isPath state → state 0 ∈ box → state 0 ≠ 0 →
          Tendsto state atTop (𝓝 equilibrium))

/-- Dumont and Thuilliez, §3.1, Propositions 2–3: for a constant removed fraction in `(0, 1)`,
the displayed closed form is periodic, is itself the capacity trajectory from its initial
post-pulse value, and attracts all capacity trajectories in the sense of their pointwise
difference tending to zero as real time tends to infinity. -/
theorem_wanted periodicCapacity_attracts (s : PulseSchedule) (hs : s.Admissible)
    (fraction : ℝ) (hfraction : fraction ∈ Ioo 0 1) :
    let orbit := s.periodicCapacity fraction
    Function.Periodic orbit s.period ∧
      (∀ t ≥ 0, s.capacity (fun _ => fraction) (orbit 0) t = orbit t) ∧
      ∀ initial : ℝ, Tendsto (fun t => s.capacity (fun _ => fraction) initial t - orbit t)
        atTop (𝓝 0)

/-- Dumont and Thuilliez, §3.1, Proposition 4, first bullet: above the sufficient persistence
bound, the limiting periodic-capacity system has a unique positive periodic population orbit.
Every solution with nonzero initial state in the rectangle for the maximum capacity converges
to that orbit when the fractions removed at the pulses converge to `fraction`. This is the
model with prescribed participation; convergence of participation gives convergence of the
removed fractions when the removal-fraction function is continuous at the limit. The
population is continuous across the pulses, with its differential equations imposed between
them. Convergence is at the same real time on the solution and the orbit. -/
theorem_wanted persistence_above_bound (p : Rates) (hp : p.Admissible)
    (s : PulseSchedule) (hs : s.Admissible) (fraction : ℝ) (hfraction : fraction ∈ Ioo 0 1)
    (hbound : s.persistenceBound p fraction < p.offspringNumber) :
    let positivePeriodic := fun orbit : ℝ → ℝ × ℝ =>
      Function.Periodic orbit s.period ∧
        p.IsTrajectory (s.periodicCapacity fraction) s.regularTimes orbit ∧
        ∀ t ≥ 0, 0 < (orbit t).1 ∧ 0 < (orbit t).2
    ∃ orbit, positivePeriodic orbit ∧
      (∀ other, positivePeriodic other → other = orbit) ∧
      ∀ (removal : ℕ → ℝ) (initialCapacity : ℝ),
        (∀ n, removal n ∈ Ioo 0 1) → Tendsto removal atTop (𝓝 fraction) →
        initialCapacity ∈ Ioc 0 s.maxCapacity →
        let box := p.populationBox s.maxCapacity
        let isPath := p.IsTrajectory (s.capacity removal initialCapacity) s.regularTimes
        (∀ initial ∈ box, ∃ state, isPath state ∧ state 0 = initial) ∧
        ∀ state, isPath state → state 0 ∈ box → state 0 ≠ 0 →
          Tendsto (fun t => dist (state t) (orbit t)) atTop (𝓝 0)

/-- The sufficient persistence bound in Proposition 4 is strictly increasing as a function
of the fraction removed at a pulse, with the other parameters fixed. -/
theorem_wanted persistenceBound_strictMonoOn (p : Rates) (hp : p.Admissible)
    (s : PulseSchedule) (hs : s.Admissible) : StrictMonoOn (s.persistenceBound p) (Ioo 0 1)

end WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted
