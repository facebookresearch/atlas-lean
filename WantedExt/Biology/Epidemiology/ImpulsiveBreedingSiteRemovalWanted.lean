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
# Fixed-capacity thresholds and the periodic scalar capacity

Dumont and Thuilliez, *Human behaviors: A threat to mosquito control?*, Mathematical
Biosciences 281 (2016), 9–23; arXiv:1510.06796, Propositions 1–3. The last statement is
an algebraic property of the bound printed in Proposition 4, not a claim that the driven
population converges to a periodic orbit.
-/

@[expose] public section

open Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
open Filter Set
open scoped Topology

namespace WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted

/-- Dumont and Thuilliez, §2, Equation (1) and Proposition 1: for positive constant capacity,
solutions from the population rectangle exist on nonnegative time and stay in the rectangle.
If the offspring number is at most one, the zero state is Lyapunov stable relative to that
rectangle and attracts every trajectory from it. This includes the zero-recruitment endpoint,
where the sex fraction or egg output vanishes and the two compartments decay without recruitment.
If the offspring number is greater than one, zero is unstable and the positive equilibrium given
by the paper is Lyapunov stable in the rectangle and attracts all nonzero initial states there.
The zero state is excluded from that basin, as in the proof of Proposition 1. -/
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
        p.velocity capacity equilibrium = 0 ∧ stable equilibrium ∧ ¬stable 0 ∧
        ∀ state, isPath state → state 0 ∈ box → state 0 ≠ 0 →
          Tendsto state atTop (𝓝 equilibrium))

/-- Dumont and Thuilliez, §3.1, Propositions 2–3: for a constant removed fraction in `[0, 1)`,
the closed form is periodic, is the capacity trajectory from its initial post-pulse value,
and attracts all scalar capacity trajectories. The real-valued extension and convergence of the
pointwise difference, including the zero-removal case, follow from the affine pulse recurrence:
the difference between two post-pulse values is multiplied by `(1 - fraction) exp(-rate * period)`.
The exponentiated between-pulse decay then gives convergence along real time. -/
theorem_wanted periodicCapacity_attracts (s : PulseSchedule) (hs : s.Admissible)
    (fraction : ℝ) (hfraction : fraction ∈ Ico 0 1) :
    let orbit := s.periodicCapacity fraction
    Function.Periodic orbit s.period ∧
      (∀ t ≥ 0, s.capacity (fun _ => fraction) (orbit 0) t = orbit t) ∧
      ∀ initial : ℝ, Tendsto (fun t => s.capacity (fun _ => fraction) initial t - orbit t)
        atTop (𝓝 0)

/-- Algebraic consequence of the formula for the sufficient bound printed in Proposition 4 of
Dumont and Thuilliez: it is strictly increasing in the fraction removed, all other parameters
fixed. Each positive factor is strictly increasing because `fraction / (1 - fraction)` is.
This statement does not apply the bound to a population trajectory. -/
theorem_wanted persistenceBound_strictMonoOn (p : Rates) (hp : p.Admissible)
    (s : PulseSchedule) (hs : s.Admissible) : StrictMonoOn (s.persistenceBound p) (Ico 0 1)

end WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted
