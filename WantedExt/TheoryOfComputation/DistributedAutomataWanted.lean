/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.DFA
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

@[expose] public section

namespace Cslib.DistributedAutomataWanted

universe u

/-- Finite nonempty labeled directed graphs, with independently indexed edge relations. -/
structure Graph (Symbol : Type u) (r : ℕ) where
  nodeCount : ℕ
  edge : Fin r → Fin (nodeCount + 1) → Fin (nodeCount + 1) → Prop
  label : Fin (nodeCount + 1) → Symbol

/-- A graph with a distinguished vertex. -/
structure PointedGraphData (Symbol : Type u) (r : ℕ) where
  graph : Graph Symbol r
  point : Fin (graph.nodeCount + 1)

/-- Isomorphisms preserve every directed relation, labels, and the distinguished vertex. -/
def Isomorphic {Symbol : Type u} {r : ℕ}
    (G H : PointedGraphData Symbol r) : Prop :=
  ∃ e : Fin (G.graph.nodeCount + 1) ≃ Fin (H.graph.nodeCount + 1),
    e G.point = H.point ∧
    (∀ v, H.graph.label (e v) = G.graph.label v) ∧
    (∀ k v w, G.graph.edge k v w ↔ H.graph.edge k (e v) (e w))

/-- Pointed graphs with isomorphic representatives identified. -/
def PointedGraph (Symbol : Type u) (r : ℕ) :=
  Quot (Isomorphic (Symbol := Symbol) (r := r))

/-- The local DFA reads a node label and one state set per relation.
For finite alphabets, its finite input and state types specify complete transition tables. -/
structure Automaton (Symbol : Type u) (r : ℕ) where
  stateCount : ℕ
  machine : DFA (Symbol × (Fin r → Set (Fin (stateCount + 1)))) (Fin (stateCount + 1))

/-- The one-relation presentation with labels incorporated during initialization. -/
structure InitializedAutomaton (Symbol : Type u) where
  stateCount : ℕ
  initial : Symbol → Fin (stateCount + 1)
  transition : Fin (stateCount + 1) → Set (Fin (stateCount + 1)) → Fin (stateCount + 1)
  accepting : Set (Fin (stateCount + 1))

/-- Semantic operations and their defining laws for synchronous distributed automata. `run A G t v`
is the state of vertex `v` at time `t`: every vertex starts in the start state, and at time `t + 1`
it applies the step function to its state, its label and, for each relation `k`, the set of time-`t`
states of its `k`-predecessors. `A` accepts a pointed graph exactly when the distinguished vertex is
in an accepting state at some time `t`, and its language is the set of isomorphism classes of
accepted pointed graphs. A one-relation pointed graph is a directed path when some relabelling of
its vertices makes its edges exactly the consecutive pairs `i → i + 1` and puts the point last. In
the initialized presentation a vertex starts in the state its label selects and then applies one
label-independent transition to its state and the set of states of its predecessors; acceptance is
defined in the same way. `storeLabels` and `uniformInitialization` translate between the two
presentations and preserve acceptance. An initialized automaton is quasi-acyclic when every closed
sequence of possible transitions is constant. `empty A` holds when `A` accepts no pointed graph, and
`directedPathEmpty A` holds when `A` accepts no pointed directed path. -/
structure DistributedAutomataData (Symbol : Type u) [Finite Symbol] where
  run : {r : ℕ} → [NeZero r] → (A : Automaton Symbol r) → (G : Graph Symbol r) →
    ℕ → Fin (G.nodeCount + 1) → Fin (A.stateCount + 1)
  run_zero : ∀ {r : ℕ} [NeZero r] (A : Automaton Symbol r) (G : Graph Symbol r) v,
    run A G 0 v = A.machine.start
  run_succ : ∀ {r : ℕ} [NeZero r] (A : Automaton Symbol r) (G : Graph Symbol r) t v,
    run A G (t + 1) v = A.machine.step (run A G t v)
      (G.label v, fun k => {q | ∃ w, G.edge k w v ∧ run A G t w = q})
  accepts : {r : ℕ} → [NeZero r] → Automaton Symbol r → PointedGraphData Symbol r → Prop
  accepts_spec : ∀ {r : ℕ} [NeZero r] (A : Automaton Symbol r) G,
    accepts A G ↔ ∃ t : ℕ, run A G.graph t G.point ∈ A.machine.accept
  language : {r : ℕ} → [NeZero r] → Automaton Symbol r → Set (PointedGraph Symbol r)
  language_spec : ∀ {r : ℕ} [NeZero r] (A : Automaton Symbol r) G,
    Quot.mk Isomorphic G ∈ language A ↔ accepts A G
  directedPath : PointedGraphData Symbol 1 → Prop
  directedPath_spec : ∀ G,
    directedPath G ↔
      ∃ e : Fin (G.graph.nodeCount + 1) ≃ Fin (G.graph.nodeCount + 1),
        (e G.point).val = G.graph.nodeCount ∧
        ∀ v w, G.graph.edge 0 v w ↔ (e v).val + 1 = (e w).val
  initializedRun : (A : InitializedAutomaton Symbol) → (G : Graph Symbol 1) →
    ℕ → Fin (G.nodeCount + 1) → Fin (A.stateCount + 1)
  initializedRun_zero : ∀ (A : InitializedAutomaton Symbol) (G : Graph Symbol 1) v,
    initializedRun A G 0 v = A.initial (G.label v)
  initializedRun_succ : ∀ (A : InitializedAutomaton Symbol) (G : Graph Symbol 1) t v,
    initializedRun A G (t + 1) v = A.transition (initializedRun A G t v)
      {q | ∃ w, G.edge 0 w v ∧ initializedRun A G t w = q}
  initializedAccepts : InitializedAutomaton Symbol → PointedGraphData Symbol 1 → Prop
  initializedAccepts_spec : ∀ (A : InitializedAutomaton Symbol) G,
    initializedAccepts A G ↔ ∃ t : ℕ, initializedRun A G.graph t G.point ∈ A.accepting
  storeLabels : Automaton Symbol 1 → InitializedAutomaton Symbol
  storeLabels_spec : ∀ (A : Automaton Symbol 1) G,
    initializedAccepts (storeLabels A) G ↔ accepts A G
  uniformInitialization : InitializedAutomaton Symbol → Automaton Symbol 1
  uniformInitialization_spec : ∀ (A : InitializedAutomaton Symbol) G,
    accepts (uniformInitialization A) G ↔ initializedAccepts A G
  quasiAcyclic : InitializedAutomaton Symbol → Prop
  quasiAcyclic_spec : ∀ (A : InitializedAutomaton Symbol),
    quasiAcyclic A ↔
      ∀ (n : ℕ) (q : Fin (n + 1) → Fin (A.stateCount + 1))
        (S : Fin n → Set (Fin (A.stateCount + 1))),
        q 0 = q (Fin.last n) →
        (∀ i : Fin n, A.transition (q i.castSucc) (S i) = q i.succ) →
        ∀ i : Fin (n + 1), q i = q 0
  empty : {r : ℕ} → [NeZero r] → Automaton Symbol r → Prop
  empty_spec : ∀ {r : ℕ} [NeZero r] (A : Automaton Symbol r),
    empty A ↔ ¬ ∃ G : PointedGraph Symbol r, G ∈ language A
  directedPathEmpty : Automaton Symbol 1 → Prop
  directedPathEmpty_spec : ∀ (A : Automaton Symbol 1),
    directedPathEmpty A ↔ ¬ ∃ G : PointedGraphData Symbol 1, directedPath G ∧ accepts A G

/-- **Distributed automata.** For every finite alphabet, construct the synchronous semantics
of deterministic finite-state machines copied to the vertices of finite nonempty labeled
`r`-relational directed graphs, for every `r ≥ 1` (expressed by `NeZero r`). Each vertex starts
in the same state and updates from its label, its previous state, and the set of previous states
of incoming neighbors for each relation. A pointed graph is accepted when its distinguished
vertex reaches an accepting state at some natural-number time, including zero. Languages
identify isomorphic pointed graphs. Directed paths have exactly the consecutive forward edges
of a nonempty chain and are pointed at its last vertex.

The one-relation presentation initializes from labels and uses a single label-independent
transition; the two presentations recognize the same pointed graphs. Quasi-acyclicity means
that every closed sequence of possible local transitions is constant, allowing self-loops.
The graph and directed-path emptiness predicates assert that no such accepted graph exists.
Finite vertex and state sets are represented by `Fin (n + 1)`. For a finite alphabet, the local
DFA input type is finite, so its total step function is precisely a complete transition table.

Source: A. Kuusisto and F. Reiter, "Emptiness problems for distributed automata",
Information and Computation 272 (2020), article 104503, doi:10.1016/j.ic.2019.104503;
GandALF 2017, EPTCS 256, pp. 210–222, doi:10.4204/EPTCS.256.15;
arXiv:1705.02609v2, Section 2 (graphs, automata, runs, acceptance and emptiness)
and Section 6 (quasi-acyclic automata). -/
public def_wanted distributedAutomata (Symbol : Type u) [Finite Symbol] :
    DistributedAutomataData Symbol

end Cslib.DistributedAutomataWanted
