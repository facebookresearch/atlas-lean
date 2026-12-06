/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.Extr

/-! # Discrete Pontryagin conditions for regional SIR vaccination -/

@[expose] public section

namespace WantedExt.Biology.RegionalVaccinationPontryaginWanted

/-- Susceptible, infectious, and removed populations of one region. -/
structure State where
  susceptible : ℝ
  infected : ℝ
  removed : ℝ

/-- Population sizes, transmission and demographic rates, control bounds, and objective weights. -/
structure Parameters (p : ℕ) where
  population : Fin p → ℝ
  transmission : Fin p → Fin p → ℝ
  death : Fin p → ℝ
  recovery : Fin p → ℝ
  lower : Fin p → ℝ
  upper : Fin p → ℝ
  infectedWeight : Fin p → ℝ
  removedWeight : Fin p → ℝ
  controlWeight : Fin p → ℝ

/-- One discrete update in region `j`; the other regions' infectives are prescribed.
The selected region's infectious coordinate varies with `x`, including in the diagonal term. -/
noncomputable def step {p : ℕ} (a : Parameters p) (j : Fin p)
    (other : Fin p → ℝ) (x : State) (u : ℝ) : State :=
  let incidence := ∑ k : Fin p,
    a.transmission j k * (if k = j then x.infected else other k) /
      a.population j * x.susceptible
  ⟨x.susceptible - incidence + a.death j * (a.population j - x.susceptible) -
      u * x.susceptible,
    x.infected + incidence - (a.recovery j + a.death j) * x.infected,
    x.removed + a.recovery j * x.infected - a.death j * x.removed + u * x.susceptible⟩

/-- Controls at `0, …, horizon - 1` and states at `0, …, horizon` satisfying the fixed initial
condition, interval control bounds, and the regional dynamics. -/
def feasible {p : ℕ} (a : Parameters p) (j : Fin p) (horizon : ℕ)
    (other : Fin horizon → Fin p → ℝ) (initial : State) :
    Set ((Fin horizon → ℝ) × (Fin (horizon + 1) → State)) :=
  {q | q.2 0 = initial ∧ ∀ i : Fin horizon,
    q.1 i ∈ Set.Icc (a.lower j) (a.upper j) ∧
      q.2 i.succ = step a j (other i) (q.2 i.castSucc) (q.1 i)}

/-- Terminal cost plus the running cost at `1, …, horizon - 1`; time `0` has no running cost. -/
noncomputable def objective {p : ℕ} (a : Parameters p) (j : Fin p) (horizon : ℕ)
    (q : (Fin horizon → ℝ) × (Fin (horizon + 1) → State)) : ℝ :=
  a.infectedWeight j * (q.2 (Fin.last horizon)).infected -
    a.removedWeight j * (q.2 (Fin.last horizon)).removed +
    ∑ i : Fin horizon, if 1 ≤ i.val then
      a.infectedWeight j * (q.2 i.castSucc).infected -
        a.removedWeight j * (q.2 i.castSucc).removed +
        a.controlWeight j / 2 * (q.1 i) ^ 2
    else 0

/-- The running cost and the next costate paired with the update right-hand sides. -/
noncomputable def hamiltonian {p : ℕ} (a : Parameters p) (j : Fin p)
    (other : Fin p → ℝ) (u : ℝ) (nextCostate x : State) : ℝ :=
  let next := step a j other x u
  a.infectedWeight j * x.infected - a.removedWeight j * x.removed +
    a.controlWeight j / 2 * u ^ 2 + nextCostate.susceptible * next.susceptible +
    nextCostate.infected * next.infected + nextCostate.removed * next.removed

/-- Hamiltonian partial derivatives, transversality, and clipped vaccination at times
`1, …, horizon - 1`. The costate's unused coordinate at time `0` is unrestricted. -/
def PontryaginConditions {p : ℕ} (a : Parameters p) (j : Fin p) (horizon : ℕ)
    (other : Fin horizon → Fin p → ℝ)
    (q : (Fin horizon → ℝ) × (Fin (horizon + 1) → State))
    (ζ : Fin (horizon + 1) → State) : Prop :=
  (ζ (Fin.last horizon)).susceptible = 0 ∧
  (ζ (Fin.last horizon)).infected = a.infectedWeight j ∧
  (ζ (Fin.last horizon)).removed = -a.removedWeight j ∧
  ∀ i : Fin horizon, 1 ≤ i.val →
    HasDerivAt
      (fun s => hamiltonian a j (other i) (q.1 i) (ζ i.succ)
        { q.2 i.castSucc with susceptible := s })
      (ζ i.castSucc).susceptible (q.2 i.castSucc).susceptible ∧
    HasDerivAt
      (fun z => hamiltonian a j (other i) (q.1 i) (ζ i.succ)
        { q.2 i.castSucc with infected := z })
      (ζ i.castSucc).infected (q.2 i.castSucc).infected ∧
    HasDerivAt
      (fun r => hamiltonian a j (other i) (q.1 i) (ζ i.succ)
        { q.2 i.castSucc with removed := r })
      (ζ i.castSucc).removed (q.2 i.castSucc).removed ∧
    q.1 i = min (max (a.lower j)
      (((ζ i.succ).susceptible - (ζ i.succ).removed) *
        (q.2 i.castSucc).susceptible / a.controlWeight j)) (a.upper j)

/-- For a finite collection of regions and a positive finite time horizon, regional vaccination
with fixed other-region infectives has an optimal control, and every optimal trajectory admits
costates satisfying the discrete Pontryagin recursions, terminal conditions, and clipped-control
formula. The regional population is conserved along every feasible trajectory.

Population denominators are positive, demographic rates and initial populations are nonnegative,
and the initial population sum equals the prescribed size. These epidemiological domain conditions
are explicit; feasibility imposes no additional state inequality constraints. The control interval
is nonempty and contained in `(0, 1)`, and all three objective weights are positive.
The running cost and interior conditions start at time `1`, although controls start at time `0`.
`HasDerivAt` records each partial derivative with the current costate as its value.

Source: O. Zakary, M. Rachik, I. Elmouki, "On the analysis of a multi-regions discrete SIR epidemic
model: an optimal control approach", International Journal of Dynamics and Control 5 (2017),
917–930, Section 2 (Equations (1)–(3)), Section 3.1 (Equations (4)–(6)), and Section 3.2
(Equations (7)–(12), Theorems 3.2.1 and 3.2.2), https://doi.org/10.1007/s40435-016-0233-2. -/
public theorem_wanted exists_optimal_and_pontryagin {p : ℕ} (a : Parameters p) (j : Fin p)
    (horizon : ℕ) (hHorizon : 1 ≤ horizon) (other : Fin horizon → Fin p → ℝ)
    (initial : State) (hPopulation : 0 < a.population j)
    (hTransmission : ∀ k, 0 ≤ a.transmission j k)
    (hDeath : 0 ≤ a.death j) (hRecovery : 0 ≤ a.recovery j)
    (hOther : ∀ i k, k ≠ j → 0 ≤ other i k)
    (hInitial : 0 ≤ initial.susceptible ∧ 0 ≤ initial.infected ∧ 0 ≤ initial.removed)
    (hTotal : initial.susceptible + initial.infected + initial.removed = a.population j)
    (hLower : 0 < a.lower j) (hBounds : a.lower j ≤ a.upper j) (hUpper : a.upper j < 1)
    (hInfectedWeight : 0 < a.infectedWeight j) (hRemovedWeight : 0 < a.removedWeight j)
    (hControlWeight : 0 < a.controlWeight j) :
    (∀ q ∈ feasible a j horizon other initial, ∀ t : Fin (horizon + 1),
      (q.2 t).susceptible + (q.2 t).infected + (q.2 t).removed = a.population j) ∧
    (∃ q ∈ feasible a j horizon other initial,
      IsMinOn (objective a j horizon) (feasible a j horizon other initial) q) ∧
    (∀ q ∈ feasible a j horizon other initial,
      IsMinOn (objective a j horizon) (feasible a j horizon other initial) q →
      ∃ ζ : Fin (horizon + 1) → State, PontryaginConditions a j horizon other q ζ)

end WantedExt.Biology.RegionalVaccinationPontryaginWanted
