/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Timed.TimedAutomaton
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Cslib.Timed.Parametric

open scoped BigOperators NNRat NNReal

/-- Comparisons allowed in a parametric clock constraint. -/
inductive Comparison
  | lt | le | eq | ge | gt

/-- A single-clock comparison against an integer-affine parameter expression. -/
structure Constraint (clocks parameters : ℕ) where
  clock : Fin clocks
  comparison : Comparison
  coefficient : Fin parameters → ℤ
  constant : ℤ

abbrev ParameterValuation (parameters : ℕ) := Fin parameters → ℚ≥0

noncomputable def Constraint.bound {H M : ℕ} (c : Constraint H M)
    (v : ParameterValuation M) : ℝ :=
  (∑ p : Fin M, (c.coefficient p : ℝ) * ((v p : ℚ) : ℝ)) + (c.constant : ℝ)

def Constraint.Sat {H M : ℕ} (c : Constraint H M) (v : ParameterValuation M)
    (ν : ClockValuation (Fin H)) : Prop :=
  match c.comparison with
  | .lt => ν.1 c.clock < c.bound v
  | .le => ν.1 c.clock ≤ c.bound v
  | .eq => ν.1 c.clock = c.bound v
  | .ge => c.bound v ≤ ν.1 c.clock
  | .gt => c.bound v < ν.1 c.clock

abbrev Guard (H M : ℕ) := List (Constraint H M)

def Guard.Sat {H M : ℕ} (g : Guard H M) (v : ParameterValuation M)
    (ν : ClockValuation (Fin H)) : Prop :=
  ∀ c ∈ g, c.Sat v ν

structure Edge (locations actions clocks parameters : ℕ) where
  source : Fin locations
  guard : Guard clocks parameters
  action : Fin actions
  reset : Finset (Fin clocks)
  target : Fin locations

/-- Finite PTA data, including integer coefficients and a designated final location. -/
structure Automaton where
  locations : ℕ
  actions : ℕ
  clocks : ℕ
  parameters : ℕ
  initial : Fin locations
  final : Fin locations
  invariant : Fin locations → Guard clocks parameters
  edges : List (Edge locations actions clocks parameters)

/-- `true` marks a lower-bound parameter; `false` marks an upper-bound parameter.
Following Definition 2, equality constraints carry no restriction. -/
def Constraint.LowerUpper {H M : ℕ} (c : Constraint H M)
    (lower : Fin M → Bool) : Prop :=
  ∀ p, match c.comparison with
    | .lt | .le => if lower p then c.coefficient p ≤ 0 else 0 ≤ c.coefficient p
    | .gt | .ge => if lower p then 0 ≤ c.coefficient p else c.coefficient p ≤ 0
    | .eq => True

def Automaton.IsLowerUpper (A : Automaton) : Prop :=
  ∃ lower : Fin A.parameters → Bool,
    (∀ ℓ, ∀ c ∈ A.invariant ℓ, c.LowerUpper lower) ∧
    (∀ e ∈ A.edges, ∀ c ∈ e.guard, c.LowerUpper lower)

abbrev Automaton.Valuation (A : Automaton) := ParameterValuation A.parameters

abbrev Automaton.Config (A : Automaton) :=
  TimedAutomaton.Config (Fin A.locations) (Fin A.clocks)

abbrev Automaton.Label (A : Automaton) := TimedAutomaton.Label (Fin A.actions)

def Automaton.Valid (A : Automaton) (v : A.Valuation) (s : A.Config) : Prop :=
  (A.invariant s.1).Sat v s.2

def Automaton.Delay (A : Automaton) (v : A.Valuation) (d : ℝ≥0)
    (s s' : A.Config) : Prop :=
  s'.1 = s.1 ∧ s'.2 = s.2.shift d ∧
    ∀ t : ℝ≥0, t ≤ d → (A.invariant s.1).Sat v (s.2.shift t)

def Automaton.Step (A : Automaton) (v : A.Valuation) (a : Fin A.actions)
    (s s' : A.Config) : Prop :=
  ∃ e ∈ A.edges, e.source = s.1 ∧ e.target = s'.1 ∧ e.action = a ∧
    A.Valid v s ∧ e.guard.Sat v s.2 ∧
    s'.2 = s.2.reset (e.reset : Set (Fin A.clocks)) ∧ A.Valid v s'

def Automaton.Transition (A : Automaton) (v : A.Valuation)
    (s : A.Config) (label : A.Label) (s' : A.Config) : Prop :=
  match label with
  | .inl d => A.Delay v d s s'
  | .inr a => A.Step v a s s'

/-- A finite alternating delay/action run, including its initial and final configurations.
A run of positive length ends with an action label, following the source's form of
configurations joined by (delay, edge) pairs ending at the state reached by the last edge;
`duration` then excludes time spent in the target location. -/
structure Run (A : Automaton) (v : A.Valuation) where
  length : ℕ
  config : Fin (length + 1) → A.Config
  label : Fin length → A.Label
  initial_location : (config 0).1 = A.initial
  initial_clocks : (config 0).2 = ClockValuation.zero (Fin A.clocks)
  initial_valid : A.Valid v (config 0)
  transition : ∀ i, A.Transition v (config i.castSucc) (label i) (config i.succ)
  alternating : ∀ i j, i.val + 1 = j.val →
    ((∃ d, label i = Sum.inl d) ↔ ¬∃ d, label j = Sum.inl d)
  last_action : ∀ h : 0 < length, ∃ a, label ⟨length - 1, by omega⟩ = Sum.inr a

def Run.endpoint {A : Automaton} {v : A.Valuation} (r : Run A v) : Fin A.locations :=
  (r.config (Fin.last r.length)).1

noncomputable def Run.duration {A : Automaton} {v : A.Valuation} (r : Run A v) : ℝ≥0 :=
  ∑ i : Fin r.length, match r.label i with
    | .inl d => d
    | .inr _ => 0

def Run.ReachedOnWay {A : Automaton} {v : A.Valuation} (r : Run A v)
    (privateLoc target : Fin A.locations) : Prop :=
  r.endpoint = target ∧ ∃ m : Fin (r.length + 1),
    (r.config m).1 = privateLoc ∧
      ∀ i : Fin (r.length + 1), i < m → (r.config i).1 ≠ target

def Run.AvoidedOnWay {A : Automaton} {v : A.Valuation} (r : Run A v)
    (privateLoc target : Fin A.locations) : Prop :=
  r.endpoint = target ∧ ∀ i, (r.config i).1 ≠ privateLoc

def dReach (A : Automaton) (v : A.Valuation)
    (privateLoc target : Fin A.locations) : Set ℝ≥0 :=
  {d | ∃ r : Run A v, r.ReachedOnWay privateLoc target ∧ r.duration = d}

def dAvoid (A : Automaton) (v : A.Valuation)
    (privateLoc target : Fin A.locations) : Set ℝ≥0 :=
  {d | ∃ r : Run A v, r.AvoidedOnWay privateLoc target ∧ r.duration = d}

/-- The opacity predicates and valuation-emptiness questions, specified by duration sets. -/
structure OpacitySpecification (A : Automaton) (privateLoc : Fin A.locations) where
  isOpaque : A.Valuation → Set ℝ≥0 → Prop
  fullyOpaque : A.Valuation → Prop
  opacityEmpty : Prop
  fullOpacityEmpty : Prop
  opaque_iff : ∀ v D, isOpaque v D ↔
    D ⊆ dReach A v privateLoc A.final ∩ dAvoid A v privateLoc A.final
  fullyOpaque_iff : ∀ v, fullyOpaque v ↔
    dReach A v privateLoc A.final = dAvoid A v privateLoc A.final
  opacityEmpty_iff : opacityEmpty ↔
    {v | ∃ D, D.Nonempty ∧ isOpaque v D} = ∅
  fullOpacityEmpty_iff : fullOpacityEmpty ↔ {v | fullyOpaque v} = ∅
  nonempty_iff : ∀ v, (∃ D, D.Nonempty ∧ isOpaque v D) ↔
    ∃ d, d ∈ dReach A v privateLoc A.final ∧ d ∈ dAvoid A v privateLoc A.final
  unreachable_fullyOpaque : ∀ v,
    (¬∃ r : Run A v, r.endpoint = A.final) → fullyOpaque v

/-- **Timed opacity of parametric timed automata.** Supply timed opacity for sets of
execution times, full timed opacity, and their parameter-valuation emptiness predicates,
with the duration-set specifications above. Clocks are nonnegative reals and parameters
are nonnegative rationals; all instance data are finite with integer-affine guards.
`Automaton.IsLowerUpper` records the lower/upper partition, with no restriction on
equality constraints. Runs enforce invariants throughout delays and guarded simultaneous
resets. Runs of positive length end with an action label, following the source's runs as
configurations joined by (delay, edge) pairs ending at (ℓₙ, μₙ), so durations exclude time
spent in the target location. Visiting requires no target occurrence before the private
visit; avoidance includes the initial and terminal configurations. Nonempty opacity
requires a duration realized by both kinds of run. Full opacity also holds when the final
location is unreachable, without any reachability hypothesis on the emptiness question.

Source: Étienne André, Didier Lime, Dylan Marinho and Jun Sun,
*Guaranteeing timed opacity using parametric timed model checking*, ACM TOSEM 31(4),
2022, DOI [10.1145/3502851](https://doi.org/10.1145/3502851),
[arXiv:2206.05438v1](https://arxiv.org/abs/2206.05438v1), §§3–4 and 6–7,
Definitions 1–2 and 9–10. This requests definitions, without a decidability claim. -/
def_wanted timedOpacity (A : Automaton) (privateLoc : Fin A.locations) :
    OpacitySpecification A privateLoc

end Cslib.Timed.Parametric
