/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Distributed automata with schedulers and their classes
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Disjoint
public import MathlibExt.Combinatorics.Graph.GraphMinor

@[expose] public section

namespace Cslib.DistributedAutomataSchedulersWanted

/-- A labeled graph over alphabet `Λ`: a finite simple graph with a labeling of its vertices.
Graphs are nonempty, finite, connected, undirected and unweighted: finiteness and lack of
orientation come from `MetaMathlibExt.FinGraph`, connectedness (hence nonemptiness) is the
`connected` field, and there are no weights. -/
public structure LabeledGraph (Λ : Type) where
  /-- The underlying finite simple graph. -/
  graph : MetaMathlibExt.FinGraph.{0}
  /-- The labeling of each vertex. -/
  labeling : graph.V → Λ
  /-- The graph is connected, hence nonempty. -/
  connected : graph.G.Connected

/-- A distributed machine over labeling alphabet `Λ`: a finite set of states, an initialization
function, a transition function mapping a state and a neighborhood count to a state, and disjoint
accepting and rejecting states. The counting bound `β` is at least 1. -/
public structure DistMachine (Λ : Type) where
  /-- The finite set of states. -/
  Q : Type
  /-- States form a finite type. -/
  finite : Finite Q
  /-- The counting bound: agents count neighbors in each state up to `β`. -/
  β : ℕ
  /-- The counting bound is at least 1. -/
  βpos : 1 ≤ β
  /-- The initialization function: initial state from the vertex label. -/
  init : Λ → Q
  /-- The transition function: next state from the current state and the neighborhood count. -/
  trans : Q → (Q → Fin (β + 1)) → Q
  /-- The accepting states. -/
  accept : Set Q
  /-- The rejecting states. -/
  reject : Set Q
  /-- Accepting and rejecting states are disjoint. -/
  disjoint : Disjoint accept reject

/-- The neighborhood count of a vertex: for a configuration `C` and a vertex `v`, the number of
neighbors of `v` in each state, capped at the counting bound `β`. -/
public noncomputable def neighborCount {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (C : G.graph.V → M.Q) (v : G.graph.V) : M.Q → Fin (M.β + 1) :=
  fun q => ⟨min (Set.ncard {w | G.graph.G.Adj v w ∧ C w = q}) M.β,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- One step of a distributed machine: from configuration `C` to `D` under selection `S`, every
selected vertex moves to the transition of its state and neighborhood count, and every other
vertex keeps its state. -/
public def StepsTo {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (C D : G.graph.V → M.Q) (S : Set G.graph.V) : Prop :=
  (∀ v ∈ S, D v = M.trans (C v) (neighborCount M G C v)) ∧ (∀ v ∉ S, D v = C v)

/-- A schedule selects every vertex infinitely often. -/
public def IsSchedule {Λ : Type} (G : LabeledGraph Λ) (σ : ℕ → Set G.graph.V) : Prop :=
  ∀ v, Set.Infinite {i | v ∈ σ i}

/-- A run of a machine on a graph: configurations starting from the initialization on the labels,
each step following some selection. -/
public def IsRun {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (ρ : ℕ → G.graph.V → M.Q) : Prop :=
  (∀ v, ρ 0 v = M.init (G.labeling v)) ∧ ∀ i, ∃ S, StepsTo M G (ρ i) (ρ (i + 1)) S

/-- A run is induced by a schedule when each step uses the schedule's selection. -/
public def InducedBy {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (ρ : ℕ → G.graph.V → M.Q) (σ : ℕ → Set G.graph.V) : Prop :=
  IsRun M G ρ ∧ ∀ i, StepsTo M G (ρ i) (ρ (i + 1)) (σ i)

/-- A configuration is accepting when all agents are in accepting states. -/
public def IsAcceptingConfig {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (C : G.graph.V → M.Q) : Prop :=
  ∀ v, C v ∈ M.accept

/-- A configuration is rejecting when all agents are in rejecting states. -/
public def IsRejectingConfig {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (C : G.graph.V → M.Q) : Prop :=
  ∀ v, C v ∈ M.reject

/-- A run accepts when all agents are eventually always in accepting states. -/
public def IsAcceptingRun {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (ρ : ℕ → G.graph.V → M.Q) : Prop :=
  ∃ I, ∀ i ≥ I, IsAcceptingConfig M G (ρ i)

/-- A run rejects when all agents are eventually always in rejecting states. -/
public def IsRejectingRun {Λ : Type} (M : DistMachine Λ) (G : LabeledGraph Λ)
    (ρ : ℕ → G.graph.V → M.Q) : Prop :=
  ∃ I, ∀ i ≥ I, IsRejectingConfig M G (ρ i)

/-- A scheduler: a selection constraint giving the permitted selections per graph (covering all
vertices), and a fairness constraint giving the permitted schedules per graph, each a schedule
with permitted selections. -/
public structure Scheduler (Λ : Type) where
  /-- The selection constraint: permitted selections for each graph. -/
  select : ∀ (G : LabeledGraph Λ), Set (Set G.graph.V)
  /-- The fairness constraint: permitted schedules for each graph. -/
  fair : ∀ (G : LabeledGraph Λ), Set (ℕ → Set G.graph.V)
  /-- Every vertex is in some permitted selection. -/
  covers : ∀ (G : LabeledGraph Λ) (v : G.graph.V), ∃ S ∈ select G, v ∈ S
  /-- Every permitted schedule is a schedule with permitted selections. -/
  fairSchedules : ∀ (G : LabeledGraph Λ) (σ : ℕ → Set G.graph.V),
    σ ∈ fair G → IsSchedule G σ ∧ ∀ i, σ i ∈ select G

/-- A run is fair when it is induced by a permitted schedule. -/
public def IsFairRun {Λ : Type} (M : DistMachine Λ) (Sched : Scheduler Λ) (G : LabeledGraph Λ)
    (ρ : ℕ → G.graph.V → M.Q) : Prop :=
  ∃ σ ∈ Sched.fair G, InducedBy M G ρ σ

/-- The consistency condition: on every graph, either all fair runs accept or all reject. -/
public def IsConsistent {Λ : Type} (M : DistMachine Λ) (Sched : Scheduler Λ) : Prop :=
  ∀ G : LabeledGraph Λ,
    (∀ ρ, IsFairRun M Sched G ρ → IsAcceptingRun M G ρ) ∨
    (∀ ρ, IsFairRun M Sched G ρ → IsRejectingRun M G ρ)

/-- A distributed automaton: a machine with a scheduler satisfying the consistency condition. -/
public structure DistAuto (Λ : Type) where
  /-- The distributed machine. -/
  machine : DistMachine Λ
  /-- The scheduler. -/
  scheduler : Scheduler Λ
  /-- The consistency condition. -/
  consistent : IsConsistent machine scheduler

/-- An automaton accepts a graph when all its fair runs on it accept. -/
public def Accepts {Λ : Type} (A : DistAuto Λ) (G : LabeledGraph Λ) : Prop :=
  ∀ ρ, IsFairRun A.machine A.scheduler G ρ → IsAcceptingRun A.machine G ρ

/-- The language of an automaton: the labeled graphs it accepts. -/
public def acceptedLanguage {Λ : Type} (A : DistAuto Λ) : Set (LabeledGraph Λ) :=
  {G | Accepts A G}

/-- Detection: existence (`d`, counting bound 1) or counting (`D`, bound above 1). -/
public inductive Detection where
  | existence : Detection
  | counting : Detection

/-- Acceptance: halting (`a`, accepting and rejecting states are absorbing) or stable consensus
(`A`, no further requirement). -/
public inductive AcceptanceMode where
  | halting : AcceptanceMode
  | stable : AcceptanceMode

/-- Selection: synchronous (all vertices each step), liberal (any set), or exclusive (exactly one
vertex). Synchronous selection is written `$` in the source. -/
public inductive SelectionMode where
  | synchronous : SelectionMode
  | liberal : SelectionMode
  | exclusive : SelectionMode

/-- Fairness: weak (`f`, every schedule with permitted selections) or strong (`F`, exactly the
strongly fair schedules). -/
public inductive FairnessMode where
  | weak : FairnessMode
  | strong : FairnessMode

/-- Existence detection (`d`): counting bound equal to 1. -/
public def IsExistenceDetection {Λ : Type} (M : DistMachine Λ) : Prop := M.β = 1

/-- Counting detection (`D`): counting bound above 1. -/
public def IsCountingDetection {Λ : Type} (M : DistMachine Λ) : Prop := 1 < M.β

/-- Halting acceptance (`a`): accepting and rejecting states are absorbing. -/
public def IsHaltingAcceptance {Λ : Type} (M : DistMachine Λ) : Prop :=
  ∀ q ∈ M.accept ∪ M.reject, ∀ N : M.Q → Fin (M.β + 1), M.trans q N = q

/-- Synchronous selection: the only permitted selection is all vertices. -/
public def IsSynchronous {Λ : Type} (Sched : Scheduler Λ) : Prop :=
  ∀ G : LabeledGraph Λ, Sched.select G = {Set.univ}

/-- Liberal selection: any selection is permitted. -/
public def IsLiberal {Λ : Type} (Sched : Scheduler Λ) : Prop :=
  ∀ G : LabeledGraph Λ, Sched.select G = Set.univ

/-- Exclusive selection: exactly the singletons are permitted. -/
public def IsExclusive {Λ : Type} (Sched : Scheduler Λ) : Prop :=
  ∀ G : LabeledGraph Λ, Sched.select G = {S | ∃ v, S = {v}}

/-- Weak fairness (`f`): every schedule with permitted selections is permitted. -/
public def IsWeaklyFair {Λ : Type} (Sched : Scheduler Λ) : Prop :=
  ∀ G : LabeledGraph Λ, Sched.fair G = {σ | IsSchedule G σ ∧ ∀ i, σ i ∈ Sched.select G}

/-- A strongly fair schedule: permitted selections at every step, and every finite sequence of
permitted selections occurs infinitely often as a consecutive block. -/
public def IsStronglyFairSchedule {Λ : Type} (Sched : Scheduler Λ) (G : LabeledGraph Λ)
    (σ : ℕ → Set G.graph.V) : Prop :=
  (∀ i, σ i ∈ Sched.select G) ∧
    ∀ (n : ℕ) (T : Fin (n + 1) → Set G.graph.V),
      (∀ i, T i ∈ Sched.select G) → Set.Infinite {j | ∀ i, σ (j + i.val) = T i}

/-- Strong fairness (`F`): exactly the strongly fair schedules are permitted. -/
public def IsStronglyFair {Λ : Type} (Sched : Scheduler Λ) : Prop :=
  ∀ G : LabeledGraph Λ, Sched.fair G = {σ | IsStronglyFairSchedule Sched G σ}

/-- The four parameters of a class `xysz`: detection, acceptance, selection, fairness. -/
public structure ParamQuad where
  /-- Detection: `d` or `D`. -/
  det : Detection
  /-- Acceptance: `a` or `A`. -/
  acc : AcceptanceMode
  /-- Selection: synchronous, liberal, or exclusive. -/
  sel : SelectionMode
  /-- Fairness: `f` or `F`. -/
  fair : FairnessMode

/-- A class written with three letters `xyz` means liberal selection: `xysz` with `s` liberal. -/
public def liberalQuad (d : Detection) (a : AcceptanceMode) (f : FairnessMode) : ParamQuad :=
  ⟨d, a, SelectionMode.liberal, f⟩

/-- Membership in the class `P`: the machine and scheduler satisfy the four parameter constraints
(stable consensus imposes no further requirement). -/
public def InClass {Λ : Type} (P : ParamQuad) (A : DistAuto Λ) : Prop :=
  (match P.det with
    | Detection.existence => IsExistenceDetection A.machine
    | Detection.counting => IsCountingDetection A.machine) ∧
  (match P.acc with
    | AcceptanceMode.halting => IsHaltingAcceptance A.machine
    | AcceptanceMode.stable => True) ∧
  (match P.sel with
    | SelectionMode.synchronous => IsSynchronous A.scheduler
    | SelectionMode.liberal => IsLiberal A.scheduler
    | SelectionMode.exclusive => IsExclusive A.scheduler) ∧
  (match P.fair with
    | FairnessMode.weak => IsWeaklyFair A.scheduler
    | FairnessMode.strong => IsStronglyFair A.scheduler)

/-- The expressive power of a class: the graph languages decided by its automata. -/
public def classPower {Λ : Type} (P : ParamQuad) : Set (Set (LabeledGraph Λ)) :=
  {L | ∃ A : DistAuto Λ, InClass P A ∧ acceptedLanguage A = L}

/-- Expressive-power equivalence of parameter classes: `P` and `Q` decide the same graph languages
over every finite labeling alphabet. -/
public def SamePower (P Q : ParamQuad) : Prop :=
  ∀ Λ : Type, Finite Λ → classPower (Λ := Λ) P = classPower (Λ := Λ) Q

/-- **The seven classes of distributed automata.** The liberal-selection classes `daf`, `Daf`,
`dAf`, `DAf`, `DaF`, `dAF`, `DAF`. -/
public def sevenClassSet : Set ParamQuad :=
  {liberalQuad Detection.existence AcceptanceMode.halting FairnessMode.weak,
   liberalQuad Detection.counting AcceptanceMode.halting FairnessMode.weak,
   liberalQuad Detection.existence AcceptanceMode.stable FairnessMode.weak,
   liberalQuad Detection.counting AcceptanceMode.stable FairnessMode.weak,
   liberalQuad Detection.counting AcceptanceMode.halting FairnessMode.strong,
   liberalQuad Detection.existence AcceptanceMode.stable FairnessMode.strong,
   liberalQuad Detection.counting AcceptanceMode.stable FairnessMode.strong}

/-- **Distributed automata with schedulers collapse into seven classes of distinct expressive
power.**

A distributed machine over a labeling alphabet `Λ` with counting bound `β ≥ 1` is a tuple
`M = (Q, δ₀, δ, Y, N)` with finite states `Q`, initialization `δ₀ : Λ → Q`, transition `δ` from a
state and a neighborhood count `Q → {0, …, β}`, and disjoint accepting/rejecting states `Y, N`.
On a nonempty finite connected undirected unweighted labeled graph, each vertex starts in `δ₀` of
its label; a configuration maps vertices to states, and each step a selection of vertices moves to
`δ` of its state and neighborhood count (neighbors per state, capped at `β`). A schedule selects
every vertex infinitely often; a run accepts (rejects) when all agents are eventually always in `Y`
(in `N`). A scheduler gives permitted selections and permitted schedules per graph; a distributed
automaton is a machine with a scheduler where on every graph all permitted runs agree. Four
parameters give classes `xysz`: detection `d` (`β = 1`) or `D` (`β > 1`); acceptance `a` (halting:
`Y, N` absorbing) or `A` (stable consensus); selection synchronous (all vertices), liberal `s`
(any set) or exclusive `S` (one vertex); fairness weak `f` (every schedule with permitted
selections) or strong `F` (exactly the strongly fair schedules). Three letters `xyz` mean liberal
selection. This is the Esparza-Reiter framework on undirected graphs with adversarial scheduling,
distinct from the synchronous Kuusisto-Reiter model on directed graphs. Vertices, states and
labels are formalized in `Type`, which suffices for the finite structures involved. Labeling
alphabets are finite, as in the source. Expressive power is compared as the family of decidable
graph languages across finite alphabets: every parameter combination has the same power as one of
the seven liberal-selection classes `daf`, `Daf`, `dAf`, `DAf`, `DaF`, `dAF`, `DAF`, uniformly in
the alphabet (a single representative class for all finite alphabets), while any two distinct
representatives are separated by some finite alphabet on which their powers differ. Pairwise
distinctness cannot hold alphabet by alphabet: over the empty alphabet there are no labeled graphs
(graphs are nonempty), so every class has the same trivial power there.

Sources: F. T. Principato, J. Esparza and P. Czerner, "Undecidability of the emptiness problem for
weak models of distributed computing", Theoretical Computer Science 1067 (2026), article 115757,
doi:10.1016/j.tcs.2026.115757, read in arXiv:2504.07339v1, Section 2 and the hierarchy diagram; the
seven-class collapse is due to J. Esparza and F. Reiter, "A classification of weak asynchronous
models of distributed computing", CONCUR 2020, doi:10.4230/LIPIcs.CONCUR.2020.10, Theorems 4, 5,
6, 7 and 11 with Figure 4 for the collapse and Section 6 for the separations. -/
public theorem_wanted distAuto_seven_classes :
    (∀ P : ParamQuad, ∃ Q ∈ sevenClassSet, SamePower P Q) ∧
      ∀ Q1 Q2 : ParamQuad, Q1 ∈ sevenClassSet → Q2 ∈ sevenClassSet → Q1 ≠ Q2 →
        ∃ Λ : Type, Finite Λ ∧ classPower (Λ := Λ) Q1 ≠ classPower (Λ := Λ) Q2

end Cslib.DistributedAutomataSchedulersWanted
