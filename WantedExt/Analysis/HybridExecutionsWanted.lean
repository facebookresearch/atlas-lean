/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

namespace MathlibExt.Analysis.HybridExecutionsWanted

/-- A hybrid automaton with arbitrary modes and set-valued resets. -/
structure HybridAutomaton (Q : Type*) (n : ℕ) where
  f : Q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  locallyLipschitz : ∀ q, LocallyLipschitzOn Set.univ (f q)
  Init : Set (Q × EuclideanSpace ℝ (Fin n))
  Dom : Q → Set (EuclideanSpace ℝ (Fin n))
  E : Set (Q × Q)
  G : Q × Q → Set (EuclideanSpace ℝ (Fin n))
  R : Q × Q → EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))

/-- `last = none` denotes an infinite sequence; `some N` denotes indices `0, …, N`.
Only a finite terminal interval may be right-open. -/
structure HybridTimeSet where
  last : Option ℕ
  start : ℕ → ℝ
  finish : ℕ → ℝ
  terminalClosed : Bool
  ordered : ∀ i, (∀ N, last = some N → i ≤ N) → start i ≤ finish i
  adjacent : ∀ i, (∀ N, last = some N → i + 1 ≤ N) → finish i = start (i + 1)

/-- The indices present in a finite or infinite hybrid time set. -/
def HybridTimeSet.Active (τ : HybridTimeSet) (i : ℕ) : Prop :=
  ∀ N, τ.last = some N → i ≤ N

/-- The interval at index `i`; every nonterminal interval is closed. -/
def HybridTimeSet.interval (τ : HybridTimeSet) (i : ℕ) : Set ℝ :=
  if τ.last = some i ∧ τ.terminalClosed = false then
    Set.Ico (τ.start i) (τ.finish i)
  else Set.Icc (τ.start i) (τ.finish i)

/-- A finite hybrid time set has a closed terminal interval. -/
def HybridTimeSet.IsFinite (τ : HybridTimeSet) : Prop :=
  (∃ N, τ.last = some N) ∧ τ.terminalClosed = true

/-- Mode and continuous-state functions on each actual interval. -/
structure HybridTrajectory (Q : Type*) (n : ℕ) where
  time : HybridTimeSet
  q : (i : ℕ) → time.Active i → time.interval i → Q
  x : (i : ℕ) → time.Active i → time.interval i → EuclideanSpace ℝ (Fin n)

/-- The state at an included time of an active interval. -/
def HybridTrajectory.stateAt {Q : Type*} {n : ℕ} (γ : HybridTrajectory Q n)
    (i : ℕ) (hi : γ.time.Active i) (t : γ.time.interval i) :
    Q × EuclideanSpace ℝ (Fin n) :=
  (γ.q i hi t, γ.x i hi t)

/-- An ambient extension used only for differentiation within the trajectory's interval. -/
noncomputable def HybridTrajectory.extension {Q : Type*} {n : ℕ}
    (γ : HybridTrajectory Q n) (i : ℕ) (hi : γ.time.Active i) :
    ℝ → EuclideanSpace ℝ (Fin n) :=
  Function.extend Subtype.val (γ.x i hi) (fun _ ↦ 0)

/-- The initial state is defined at the first interval's left endpoint and belongs to `Init`. -/
def InitialCondition {Q : Type*} {n : ℕ} (H : HybridAutomaton Q n)
    (γ : HybridTrajectory Q n) : Prop :=
  ∃ ht : γ.time.start 0 ∈ γ.time.interval 0,
    γ.stateAt 0 (fun N _ ↦ Nat.zero_le N) ⟨γ.time.start 0, ht⟩ ∈ H.Init

/-- Every adjacent pair satisfies the edge, departing guard, and arriving reset conditions. -/
def DiscreteEvolution {Q : Type*} {n : ℕ} (H : HybridAutomaton Q n)
    (γ : HybridTrajectory Q n) : Prop :=
  ∀ i (hi : γ.time.Active i) (hj : γ.time.Active (i + 1)),
    ∃ ht : γ.time.finish i ∈ γ.time.interval i,
    ∃ hu : γ.time.start (i + 1) ∈ γ.time.interval (i + 1),
      let p := γ.stateAt i hi ⟨γ.time.finish i, ht⟩
      let p' := γ.stateAt (i + 1) hj ⟨γ.time.start (i + 1), hu⟩
      (p.1, p'.1) ∈ H.E ∧ p.2 ∈ H.G (p.1, p'.1) ∧
        p'.2 ∈ H.R (p.1, p'.1) p.2

/-- Constant modes and the ODE on the actual interval, with the domain required only
on its half-open part `[start i, finish i)`. -/
def ContinuousEvolution {Q : Type*} {n : ℕ} (H : HybridAutomaton Q n)
    (γ : HybridTrajectory Q n) : Prop :=
  ∀ i (hi : γ.time.Active i),
    (∀ t u : γ.time.interval i, γ.q i hi t = γ.q i hi u) ∧
    (∀ t : γ.time.interval i,
      HasDerivWithinAt (γ.extension i hi) (H.f (γ.q i hi t) (γ.x i hi t))
        (γ.time.interval i) t) ∧
    (∀ t : γ.time.interval i, (t : ℝ) < γ.time.finish i →
      γ.x i hi t ∈ H.Dom (γ.q i hi t))

/-- The execution predicates and final-state relation, specified by their defining clauses. -/
structure ExecutionDefinitions {Q : Type*} {n : ℕ} (H : HybridAutomaton Q n) where
  execution : HybridTrajectory Q n → Prop
  execution_iff : ∀ γ, execution γ ↔
    InitialCondition H γ ∧ DiscreteEvolution H γ ∧ ContinuousEvolution H γ
  finiteExecution : HybridTrajectory Q n → Prop
  finiteExecution_iff : ∀ γ, finiteExecution γ ↔ execution γ ∧ γ.time.IsFinite
  finalState : HybridTrajectory Q n → Q × EuclideanSpace ℝ (Fin n) → Prop
  finalState_iff : ∀ γ s, finalState γ s ↔
    finiteExecution γ ∧
      ∃ (N : ℕ) (hi : γ.time.Active N) (ht : γ.time.finish N ∈ γ.time.interval N),
        γ.time.last = some N ∧ γ.stateAt N hi ⟨γ.time.finish N, ht⟩ = s
  reachable : Q × EuclideanSpace ℝ (Fin n) → Prop
  reachable_iff : ∀ s, reachable s ↔ ∃ γ, finalState γ s

/-- **Executions of a hybrid automaton.** For an automaton on arbitrary modes `Q`
and continuous state space `ℝⁿ`, with a locally Lipschitz vector field in each mode,
initial states, mode domains, mode-pair edges, guards, and set-valued resets, give
the execution, finite-execution, final-state, and reachability definitions.

A hybrid time set is a finite or infinite sequence of adjoining intervals with
ordered endpoints. Nonterminal intervals are closed; a finite terminal interval
may be closed or right-open. Zero-duration closed intervals are allowed. Each
interval carries its own mode and continuous-state functions. An execution starts
in `Init`; at each adjoining endpoint its mode pair is an edge, its departing
state satisfies the guard, and its arriving state belongs to the reset set.
Within each interval the mode is constant, the continuous state solves the ODE,
and the domain condition holds on `[start, finish)` only. A finite execution has
a finite interval sequence with closed terminal interval; its final state is the
terminal endpoint pair. Reachable states are precisely these final states.

Endpoint evaluations require membership in the actual interval: an empty
right-open interval cannot supply an initial or arriving state. The ambient
extension of `x` is used only with `HasDerivWithinAt` on that interval, imposing
no differential equation outside it. `finalState` is the graph of the final-state
map on finite executions, so it never evaluates an excluded terminal endpoint.

Source: J. Lygeros, *Lecture Notes on Hybrid Systems*, ENSIETA, 2004,
Definitions 3.1 (p. 21), 3.2 (p. 23), 3.3–3.4 (p. 25), 3.5 (p. 26),
and 4.1 (p. 29), https://people.eecs.berkeley.edu/~sastry/ee291e/lygeros.pdf. -/
def_wanted hybridExecutions {Q : Type*} {n : ℕ} (H : HybridAutomaton Q n) :
    ExecutionDefinitions H

end MathlibExt.Analysis.HybridExecutionsWanted
