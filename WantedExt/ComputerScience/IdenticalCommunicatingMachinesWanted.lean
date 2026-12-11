/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Undecidability for two identical communicating finite-state machines

Two copies of the same finite transition table share two perfect unbounded FIFO channels, one in
each direction. Finiteness of the set of reachable configurations and finiteness of the tree of
finite histories are different decision problems. Both are undecidable for initial machines, even
when each copy starts at the designated state and both channels are empty.
-/

@[expose] public section

namespace Cslib.CommunicatingFiniteStateMachines

open Cslib.Decidability (TM2Decidable)

/-- A transition `(p, (send, a), q)` moves from `p` to `q` by sending `a` if `send` is true,
or by receiving `a` otherwise.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6. The Boolean and
tuple encoding of their two action tags is defined here. -/
abbrev Transition := ℕ × (Bool × ℕ) × ℕ

/-- A finite machine, with its state and message names numbered separately from zero.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6. The numeric
enumeration and table-as-list representation of the finite sets are defined here. -/
structure Machine where
  /-- The number of states. -/
  stateCount : ℕ
  /-- The number of message symbols. -/
  alphabetSize : ℕ
  /-- The designated local start state. -/
  start : ℕ
  /-- The finite transition table. Repetition in this list does not change the relation. -/
  transitions : List Transition

/-- The machine is encoded by its three numeric fields and its finite list of transitions.

Source: The Lean encoding is defined here for the finite data of Finkel and McKenzie (1997),
§2.1, doi:10.1016/S0304-3975(96)00026-6. -/
instance instPrimcodableMachine : Primcodable Machine :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ × List Transition)
    { toFun := fun M ↦ (M.stateCount, M.alphabetSize, M.start, M.transitions)
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A local edge, ignoring whether a receive would be enabled in a global configuration.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6. The unlabelled
relation defined here forgets the action tag and message on each local transition. -/
def Machine.LocalStep (M : Machine) (p q : ℕ) : Prop :=
  ∃ (send : Bool) (a : ℕ), (p, (send, a), q) ∈ M.transitions

/-- An initial machine has a valid finite table and each locally accessible state can return
to the designated start by one or more transitions in the local graph.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
an initial machine. The finite state and alphabet bounds specify validity of this encoding. -/
def Machine.IsInitial (M : Machine) : Prop :=
  M.start < M.stateCount ∧
    (∀ t ∈ M.transitions,
      t.1 < M.stateCount ∧ t.2.1.2 < M.alphabetSize ∧ t.2.2 < M.stateCount) ∧
    ∀ q, Relation.ReflTransGen M.LocalStep M.start q →
      Relation.TransGen M.LocalStep q M.start

/-- The local states of the left and right copies, followed by the left-to-right and
right-to-left channel words, each with its head at the beginning of the list.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
a global state. The words are represented by lists here. -/
abbrev Configuration := ℕ × ℕ × List ℕ × List ℕ

/-- A configuration uses only state and symbol names in the machine's finite ranges.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, the state and
alphabet domains of the global quadruple. Numeric range checks are specific to this encoding. -/
def Machine.ValidConfiguration (M : Machine) : Configuration → Prop
  | (p, q, u, v) =>
    p < M.stateCount ∧ q < M.stateCount ∧
      (∀ a ∈ u, a < M.alphabetSize) ∧ ∀ a ∈ v, a < M.alphabetSize

/-- The configuration with both copies at the designated start and both channels empty.

Source: Finkel and McKenzie (1997), §4 before Lemma 4.1 in the authors' copy,
doi:10.1016/S0304-3975(96)00026-6, their initial global state with both channel words empty. -/
def Machine.emptyStart (M : Machine) : Configuration := (M.start, M.start, [], [])

/-- One transition by either copy. Sending appends a symbol, receiving removes a matching
head, and the other local state and the other queue stay unchanged. Both copies use `M`.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, the two cases of
one-step reachability. Each case here has a constructor for each choice of active machine. -/
inductive Step (M : Machine) : Configuration → Configuration → Prop where
  | sendLeft {p p' q a : ℕ} {u v : List ℕ} (h : (p, (true, a), p') ∈ M.transitions) :
      Step M (p, q, u, v) (p', q, u ++ [a], v)
  | sendRight {p q q' a : ℕ} {u v : List ℕ} (h : (q, (true, a), q') ∈ M.transitions) :
      Step M (p, q, u, v) (p, q', u, v ++ [a])
  | receiveLeft {p p' q a : ℕ} {u v : List ℕ} (h : (p, (false, a), p') ∈ M.transitions) :
      Step M (p, q, u, a :: v) (p', q, u, v)
  | receiveRight {p q q' a : ℕ} {u v : List ℕ} (h : (q, (false, a), q') ∈ M.transitions) :
      Step M (p, q, a :: u, v) (p, q', u, v)

/-- All configurations that can occur after finitely many steps from `c`, including `c`.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
the reachability set. Here finite-step reachability is the reflexive transitive closure. -/
def reachableConfigurations (M : Machine) (c : Configuration) : Set Configuration :=
  {c' | Relation.ReflTransGen (Step M) c c'}

/-- The nodes of the reachability tree, encoded by finite paths from `c` with the initial
configuration omitted. The empty list encodes the root; paths with the same endpoint but
different histories are separate nodes.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
the reachability tree. The representation of each node by its path from the root is given here. -/
def reachabilityTree (M : Machine) (c : Configuration) : Set (List Configuration) :=
  {path | (c :: path).IsChain (Step M)}

/-- **Undecidability for two identical initial communicating machines.** There is no algorithm
that decides whether the reachable configuration set is finite, and none that decides whether
the reachability tree is finite. Each claim is stated twice: for an input consisting of the
machine and an arbitrary valid initial global configuration, and for the restricted problem in
which the machine is the only input and its two copies start at its designated state with empty
channels. A multi-stack Turing machine need only give the right answer on the indicated valid
inputs; the total machine's answers on invalid encodings are unrestricted.

Source: A. Finkel and P. McKenzie, *Verifying identical communicating processes is undecidable*,
Theoret. Comput. Sci. 174 (1997), 217–230, doi:10.1016/S0304-3975(96)00026-6; Section 2.1 and
Theorems 3.9 and 4.2 in the authors' copy. -/
theorem_wanted not_tm2Decidable_boundedness_and_finiteReachabilityTree :
    (¬ ∃ p : Machine × Configuration → Prop, TM2Decidable p ∧
      ∀ M c, M.IsInitial → M.ValidConfiguration c →
        (p (M, c) ↔ (reachableConfigurations M c).Finite)) ∧
    (¬ ∃ p : Machine × Configuration → Prop, TM2Decidable p ∧
      ∀ M c, M.IsInitial → M.ValidConfiguration c →
        (p (M, c) ↔ (reachabilityTree M c).Finite)) ∧
    (¬ ∃ p : Machine → Prop, TM2Decidable p ∧
      ∀ M, M.IsInitial → (p M ↔ (reachableConfigurations M M.emptyStart).Finite)) ∧
    (¬ ∃ p : Machine → Prop, TM2Decidable p ∧
      ∀ M, M.IsInitial → (p M ↔ (reachabilityTree M M.emptyStart).Finite))

end Cslib.CommunicatingFiniteStateMachines
