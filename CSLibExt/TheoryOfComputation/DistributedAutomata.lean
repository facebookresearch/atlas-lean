/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Distributed automata

A distributed automaton runs one deterministic finite-state machine on every node of a finite
labeled directed graph with `r` edge relations. In synchronous rounds, every node updates its
state from its label, its own state and, for each relation, the set of states of its incoming
neighbors. A pointed graph is accepted when its distinguished node is in an accepting state at
some time.

This file defines finite nonempty labeled directed graphs, pointed graphs and their isomorphism
classes, and the two presentations of the automata: one start state with transitions that read
the label, and, for one relation, an initialization from labels with one transition function.
It then constructs their semantics: runs, acceptance, languages of isomorphism classes, directed
paths, the translations between the two presentations, quasi-acyclicity, and the emptiness and
directed-path emptiness predicates.

## Main definitions

* `Cslib.DistributedAutomataWanted.Graph`, `PointedGraphData`, `Isomorphic` and `PointedGraph`:
  graphs, pointed graphs, isomorphism, and pointed graphs up to isomorphism.
* `Cslib.DistributedAutomataWanted.Automaton` and `InitializedAutomaton`: the two presentations.
* `Cslib.DistributedAutomataWanted.distributedAutomata`: the semantics, as a
  `DistributedAutomataData` whose laws specify every operation.

## Implementation notes

The semantics is used through the fields of `DistributedAutomataData` and their laws; the body
of `distributedAutomata` is not exposed. Runs are defined by recursion on time. Isomorphisms of
graphs commute with runs (by induction on time), so acceptance is invariant under isomorphism of
pointed graphs and defines the language on the quotient. To store labels in states, the states
of the initialized automaton code the pairs of a state and a label, plus one code that no run
visits. Conversely, the automaton with one start state adds a fresh start state and follows the
initialized automaton one round later, which leaves acceptance unchanged.

## References

* [A. Kuusisto and F. Reiter, *Emptiness problems for distributed automata*
  (Sections 2 and 6)][kuusisto2017emptiness]
-/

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

variable {Symbol : Type u}

/-! ### Runs, acceptance and languages -/

/-- The synchronous run: the state of vertex `v` at time `t`. -/
private def synchronousRun {r : ℕ} (A : Automaton Symbol r) (G : Graph Symbol r) :
    ℕ → Fin (G.nodeCount + 1) → Fin (A.stateCount + 1)
  | 0 => fun _ => A.machine.start
  | t + 1 => fun v => A.machine.step (synchronousRun A G t v)
      (G.label v, fun k => {q | ∃ w, G.edge k w v ∧ synchronousRun A G t w = q})

/-- Acceptance: the distinguished vertex is in an accepting state at some time. -/
private def AcceptsAt {r : ℕ} (A : Automaton Symbol r) (G : PointedGraphData Symbol r) : Prop :=
  ∃ t : ℕ, synchronousRun A G.graph t G.point ∈ A.machine.accept

/-- A bijection of vertices that preserves labels and every edge relation commutes with runs. -/
private theorem synchronousRun_equiv {r : ℕ} (A : Automaton Symbol r) {G H : Graph Symbol r}
    (e : Fin (G.nodeCount + 1) ≃ Fin (H.nodeCount + 1))
    (hlabel : ∀ v, H.label (e v) = G.label v)
    (hedge : ∀ k v w, G.edge k v w ↔ H.edge k (e v) (e w)) (t : ℕ) (v : Fin (G.nodeCount + 1)) :
    synchronousRun A H t (e v) = synchronousRun A G t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hsets : ∀ k, {q | ∃ w, H.edge k w (e v) ∧ synchronousRun A H t w = q} =
        {q | ∃ w, G.edge k w v ∧ synchronousRun A G t w = q} := by
      intro k
      ext q
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨e.symm w, ?_, ?_⟩
        · rw [hedge, Equiv.apply_symm_apply]
          exact hw
        · rw [← ih, Equiv.apply_symm_apply]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e w, (hedge k w v).1 hw, ih w⟩
    simp only [synchronousRun, hlabel, ih, hsets]

/-- Acceptance is invariant under isomorphism of pointed graphs. -/
private theorem acceptsAt_iff_of_isomorphic {r : ℕ} (A : Automaton Symbol r)
    {G H : PointedGraphData Symbol r} (h : Isomorphic G H) : AcceptsAt A G ↔ AcceptsAt A H := by
  obtain ⟨e, hpoint, hlabel, hedge⟩ := h
  simp only [AcceptsAt, ← hpoint, synchronousRun_equiv A e hlabel hedge]

/-- The language: the isomorphism classes of accepted pointed graphs. -/
private def languageOf {r : ℕ} (A : Automaton Symbol r) : Set (PointedGraph Symbol r) :=
  {G | Quot.lift (AcceptsAt A) (fun _ _ h => propext (acceptsAt_iff_of_isomorphic A h)) G}

/-- Directed paths: a relabelling of the vertices makes the edges exactly the consecutive pairs
and puts the point last. -/
private def IsDirectedPath (G : PointedGraphData Symbol 1) : Prop :=
  ∃ e : Fin (G.graph.nodeCount + 1) ≃ Fin (G.graph.nodeCount + 1),
    (e G.point).val = G.graph.nodeCount ∧
    ∀ v w, G.graph.edge 0 v w ↔ (e v).val + 1 = (e w).val

/-! ### The initialized presentation -/

/-- The run of an initialized automaton: the state of vertex `v` at time `t`. -/
private def initializedRunOf (A : InitializedAutomaton Symbol) (G : Graph Symbol 1) :
    ℕ → Fin (G.nodeCount + 1) → Fin (A.stateCount + 1)
  | 0 => fun v => A.initial (G.label v)
  | t + 1 => fun v => A.transition (initializedRunOf A G t v)
      {q | ∃ w, G.edge 0 w v ∧ initializedRunOf A G t w = q}

/-- Acceptance by an initialized automaton. -/
private def InitializedAcceptsAt (A : InitializedAutomaton Symbol)
    (G : PointedGraphData Symbol 1) : Prop :=
  ∃ t : ℕ, initializedRunOf A G.graph t G.point ∈ A.accepting

/-! ### From one start state to an initialization from labels -/

/-- Codes for the pairs of a state in `Fin (n + 1)` and a symbol; the code `0` codes no pair. -/
private noncomputable def pairCode (Symbol : Type u) [Finite Symbol] (n : ℕ) :
    Fin (@Fintype.card (Fin (n + 1) × Symbol) (Fintype.ofFinite _) + 1) ≃
      Option (Fin (n + 1) × Symbol) :=
  (finSuccEquiv _).trans (Equiv.optionCongr (@Fintype.equivFin _ (Fintype.ofFinite _)).symm)

/-- The label stored in the state: the code of the pair of a state of `A` and the vertex's label
follows the run of `A`, and the label never changes. -/
private noncomputable abbrev storeLabelsOf [Finite Symbol] (A : Automaton Symbol 1) :
    InitializedAutomaton Symbol where
  stateCount := @Fintype.card (Fin (A.stateCount + 1) × Symbol) (Fintype.ofFinite _)
  initial a := (pairCode Symbol A.stateCount).symm (some (A.machine.start, a))
  transition s S := (pairCode Symbol A.stateCount).symm ((pairCode Symbol A.stateCount s).map
    fun p => (A.machine.step p.1
      (p.2, fun _ => {q | ∃ a, (pairCode Symbol A.stateCount).symm (some (q, a)) ∈ S}), p.2))
  accepting := {s | ∃ p, pairCode Symbol A.stateCount s = some p ∧ p.1 ∈ A.machine.accept}

/-- The run with stored labels codes, at every vertex and time, the run of `A` and the label. -/
private theorem initializedRunOf_storeLabelsOf [Finite Symbol] (A : Automaton Symbol 1)
    (G : Graph Symbol 1) (t : ℕ) (v : Fin (G.nodeCount + 1)) :
    initializedRunOf (storeLabelsOf A) G t v =
      (pairCode Symbol A.stateCount).symm (some (synchronousRun A G t v, G.label v)) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hset : {q | ∃ a, (pairCode Symbol A.stateCount).symm (some (q, a)) ∈
        {s | ∃ w, G.edge 0 w v ∧
          (pairCode Symbol A.stateCount).symm (some (synchronousRun A G t w, G.label w)) = s}} =
        {q | ∃ w, G.edge 0 w v ∧ synchronousRun A G t w = q} := by
      ext q
      constructor
      · rintro ⟨a, w, hw, hq⟩
        have hpair := (pairCode Symbol A.stateCount).symm.injective hq
        simp only [Option.some.injEq, Prod.mk.injEq] at hpair
        exact ⟨w, hw, hpair.1⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨G.label w, w, hw, rfl⟩
    have hk : (fun _ : Fin 1 => {q | ∃ w, G.edge 0 w v ∧ synchronousRun A G t w = q}) =
        fun k => {q | ∃ w, G.edge k w v ∧ synchronousRun A G t w = q} := by
      funext k
      rw [Subsingleton.elim k 0]
    simp only [initializedRunOf, synchronousRun, ih, Equiv.apply_symm_apply, Option.map_some,
      hset, hk]

/-- Storing labels preserves acceptance. -/
private theorem initializedAcceptsAt_storeLabelsOf [Finite Symbol] (A : Automaton Symbol 1)
    (G : PointedGraphData Symbol 1) :
    InitializedAcceptsAt (storeLabelsOf A) G ↔ AcceptsAt A G := by
  simp only [InitializedAcceptsAt, AcceptsAt, initializedRunOf_storeLabelsOf]
  simp

/-! ### From an initialization from labels to one start state -/

/-- One start state: from the fresh state `0`, every vertex moves to the state its label selects,
and the state `q.succ` then follows the initialized automaton's state `q`, one round later. -/
private abbrev uniformOf (A : InitializedAutomaton Symbol) : Automaton Symbol 1 where
  stateCount := A.stateCount + 1
  machine :=
    { step := fun s x => Fin.cases (A.initial x.1).succ
        (fun q => (A.transition q {p | p.succ ∈ x.2 0}).succ) s
      start := 0
      accept := Fin.succ '' A.accepting }

/-- With one start state, the run at time `t + 1` is the initialized run at time `t`. -/
private theorem synchronousRun_uniformOf (A : InitializedAutomaton Symbol) (G : Graph Symbol 1)
    (t : ℕ) (v : Fin (G.nodeCount + 1)) :
    synchronousRun (uniformOf A) G (t + 1) v = (initializedRunOf A G t v).succ := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hset : {p : Fin (A.stateCount + 1) | p.succ ∈
        {q | ∃ w, G.edge 0 w v ∧ synchronousRun (uniformOf A) G (t + 1) w = q}} =
        {q | ∃ w, G.edge 0 w v ∧ initializedRunOf A G t w = q} := by
      ext p
      simp only [ih, Set.mem_ofPred_eq, Fin.succ_inj]
    change (uniformOf A).machine.step (synchronousRun (uniformOf A) G (t + 1) v)
      (G.label v, fun k => {q | ∃ w, G.edge k w v ∧ synchronousRun (uniformOf A) G (t + 1) w = q}) =
        (initializedRunOf A G (t + 1) v).succ
    rw [ih]
    change (A.transition (initializedRunOf A G t v) {p : Fin (A.stateCount + 1) | p.succ ∈
        {q | ∃ w, G.edge 0 w v ∧ synchronousRun (uniformOf A) G (t + 1) w = q}}).succ = _
    rw [hset]
    rfl

/-- One start state preserves acceptance: at time `0` no vertex accepts. -/
private theorem acceptsAt_uniformOf (A : InitializedAutomaton Symbol)
    (G : PointedGraphData Symbol 1) : AcceptsAt (uniformOf A) G ↔ InitializedAcceptsAt A G := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      obtain ⟨q, -, hq⟩ := ht
      exact absurd hq (Fin.succ_ne_zero q)
    | succ t =>
      rw [synchronousRun_uniformOf] at ht
      exact ⟨t, (Fin.succ_injective _).mem_set_image.1 ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by rw [synchronousRun_uniformOf]; exact Set.mem_image_of_mem _ ht⟩

/-! ### The semantics -/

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
@[no_expose] noncomputable def distributedAutomata (Symbol : Type u) [Finite Symbol] :
    DistributedAutomataData Symbol where
  run A G := synchronousRun A G
  run_zero _ _ _ := rfl
  run_succ _ _ _ _ := rfl
  accepts A G := AcceptsAt A G
  accepts_spec _ _ := Iff.rfl
  language A := languageOf A
  language_spec _ _ := Iff.rfl
  directedPath G := IsDirectedPath G
  directedPath_spec _ := Iff.rfl
  initializedRun A G := initializedRunOf A G
  initializedRun_zero _ _ _ := rfl
  initializedRun_succ _ _ _ _ := rfl
  initializedAccepts A G := InitializedAcceptsAt A G
  initializedAccepts_spec _ _ := Iff.rfl
  storeLabels A := storeLabelsOf A
  storeLabels_spec A G := initializedAcceptsAt_storeLabelsOf A G
  uniformInitialization A := uniformOf A
  uniformInitialization_spec A G := acceptsAt_uniformOf A G
  quasiAcyclic A := ∀ (n : ℕ) (q : Fin (n + 1) → Fin (A.stateCount + 1))
      (S : Fin n → Set (Fin (A.stateCount + 1))),
      q 0 = q (Fin.last n) →
      (∀ i : Fin n, A.transition (q i.castSucc) (S i) = q i.succ) →
      ∀ i : Fin (n + 1), q i = q 0
  quasiAcyclic_spec _ := Iff.rfl
  empty A := ¬ ∃ G, G ∈ languageOf A
  empty_spec _ := Iff.rfl
  directedPathEmpty A := ¬ ∃ G : PointedGraphData Symbol 1, IsDirectedPath G ∧ AcceptsAt A G
  directedPathEmpty_spec _ := Iff.rfl

end Cslib.DistributedAutomataWanted
