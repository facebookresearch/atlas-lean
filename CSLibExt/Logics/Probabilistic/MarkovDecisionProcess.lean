/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Markov decision processes and adversaries

The data of a labelled finite Markov decision process, its histories, its randomized
history-dependent adversaries, its infinite paths and the cylinder σ-algebra on them, together
with the product formula giving a history's probability under an adversary.

This module carries no wanted statement. The theorem that an adversary induces a labelled DTMC,
and so a path measure, is `WantedExt.Logic.MarkovDecisionProcessWanted`; the declarations here
keep their original names so the graph's links stay valid.

## References

* V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, "Automated verification techniques for
  probabilistic systems", SFM 2011, LNCS 6659, §3, Definitions 4, 7, 8 and 10,
  <https://www.prismmodelchecker.org/papers/sfm11.pdf>.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic.MarkovDecisionProcessWanted

/-- A Markov decision process has finite state and action sets, an initial state, and a set of
labels at each state. Each state/action pair either is disabled or specifies a probability
distribution on successor states; every state has an enabled action. -/
structure MDP (S A AP : Type*) [Fintype S] [Fintype A] where
  /-- The designated start state. -/
  initial : S
  /-- Each state/action pair is disabled (`none`) or gives a successor distribution. -/
  transition : S → A → Option (PMF S)
  /-- The atomic propositions holding at each state. -/
  label : S → Set AP
  no_deadlocks : ∀ s, ∃ a p, transition s a = some p

/-- An action is enabled at a state when the transition there supplies a distribution. -/
def Enabled {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (a : A) : Prop :=
  ∃ p, M.transition s a = some p

/-- The weight from `s` to `t` under action `a` is `p t` if the transition at `(s, a)` supplies the
distribution `p`, and zero if the action is disabled. -/
def weight {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (a : A) (t : S) : ℝ≥0∞ :=
  match M.transition s a with
  | none => 0
  | some p => p t

/-- The empty list is legal from any state. A list beginning with `(a, t)` is legal from `s` exactly
when `a` is enabled at `s`, the transition to `t` has positive weight, and the remaining list is
legal from `t`. -/
def Legal {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : List (A × S) → Prop
  | [] => True
  | (a, t) :: l => Enabled M s a ∧ 0 < weight M s a t ∧ Legal M t l

/-- Finite paths retain the initial state and every action/successor pair. -/
def History {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) :=
  {p : S × List (A × S) // Legal M p.1 p.2}

instance {S A AP : Type*} [Fintype S] [Fintype A] (M : MDP S A AP) :
    Countable (History M) :=
  Subtype.countable

/-- The state a history starts from. -/
def History.origin {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : S :=
  ρ.val.1

/-- The state a history ends at, following its action/successor pairs from the origin. -/
def History.last {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : S :=
  ρ.val.2.foldl (fun _ p => p.2) ρ.origin

/-- The number of steps in a history. -/
def History.length {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) : ℕ :=
  ρ.val.2.length

/-- The zero-step history at a state. -/
def root {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : History M :=
  ⟨(s, []), True.intro⟩

theorem legal_take {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) (l : List (A × S))
    (h : Legal M s l) (n : ℕ) : Legal M s (l.take n) := by
  induction l generalizing s n with
  | nil => simp [Legal]
  | cons p l ih =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨h.1, h.2.1, ih p.2 h.2.2 n⟩

/-- The history's first `n` steps, legal because a prefix of a legal list is legal. -/
def History.prefix {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ : History M) (n : ℕ) : History M :=
  ⟨(ρ.origin, ρ.val.2.take n), legal_take M ρ.origin ρ.val.2 ρ.property n⟩

/-- One history extends another by a single action/successor step. -/
def IsExtension {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (ρ η : History M) (a : A) (t : S) : Prop :=
  η.val = (ρ.origin, ρ.val.2 ++ [(a, t)])

/-- A randomized, history-dependent adversary chooses only enabled actions. -/
structure Adversary {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) where
  /-- The distribution on actions chosen after each history. -/
  actionLaw : History M → PMF A
  /-- Only enabled actions receive positive probability. -/
  admissible : ∀ ρ a, 0 < actionLaw ρ a → Enabled M ρ.last a

/-- An adversary is deterministic when every history's action law is a point mass. -/
def Adversary.Deterministic {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) : Prop :=
  ∀ ρ, ∃ a, σ.actionLaw ρ = PMF.pure a

/-- Histories with the same final state receive the same law, regardless of their origins. -/
def Adversary.Memoryless {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) : Prop :=
  ∀ ρ η, ρ.last = η.last → σ.actionLaw ρ = σ.actionLaw η

/-- Infinite MDP paths retain actions and have positive, enabled transitions. -/
structure InfinitePath {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) where
  /-- The state visited at each time. -/
  states : ℕ → S
  /-- The action taken at each time. -/
  actions : ℕ → A
  starts : states 0 = s
  step_enabled : ∀ i, Enabled M (states i) (actions i)
  step_pos : ∀ i, 0 < weight M (states i) (actions i) (states (i + 1))

/-- The path's first `n` steps, as the underlying data of a history. -/
def InfinitePath.trace {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} (x : InfinitePath M s) (n : ℕ) :
    S × List (A × S) :=
  (x.states 0, List.ofFn (fun i : Fin n => (x.actions i, x.states (i + 1))))

/-- Time zero has no previous action; each later coordinate retains the action just taken. -/
def InfinitePath.encode {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} {s : S} (x : InfinitePath M s) : ℕ → Option A × S
  | 0 => (none, x.states 0)
  | n + 1 => (some (x.actions n), x.states (n + 1))

/-- The cylinder of a history: the paths whose prefix of that length is that history. -/
def cylinder {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (s : S) (ρ : History M) : Set (InfinitePath M s) :=
  {x | x.trace ρ.length = ρ.val}

instance {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MDP S A AP) (s : S) : MeasurableSpace (InfinitePath M s) :=
  MeasurableSpace.generateFrom (range (cylinder s : History M → Set (InfinitePath M s)))

/-- A history's probability under an adversary: the product over its steps of the action
probability times the transition weight. -/
noncomputable def History.probability {S A AP : Type*} [Fintype S] [Fintype A]
    {M : MDP S A AP} (σ : Adversary M) (ρ : History M) : ℝ≥0∞ :=
  ∏ i : Fin ρ.length,
    σ.actionLaw (ρ.prefix i) (ρ.val.2.get i).1 *
      weight M (ρ.prefix i).last (ρ.val.2.get i).1 (ρ.val.2.get i).2
end Cslib.Probabilistic.MarkovDecisionProcessWanted
