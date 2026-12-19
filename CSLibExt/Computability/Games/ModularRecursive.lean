/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Languages.OmegaLanguage
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation

/-!
# Modular strategies on recursive game graphs

A single-entry recursive game graph has local transitions, calls and returns. A call suspends the
caller's local history and begins an empty history at the callee's entry. Returning resumes the
caller without making the callee's vertices available to the strategy.

## References

* I. De Crescenzo, S. La Torre and Y. Velner, *Visibly Pushdown Modular Games*, §2,
  <https://arxiv.org/abs/1408.5969v1>.
-/

@[expose] public section

namespace Cslib.Games.ModularRecursive

/-- A single-entry recursive game graph with finite modules, nodes, call boxes and atomic
propositions. Transitions leave nodes or returns and enter nodes or calls. Calls and returns
have automatic stack actions. Sinks and exits of the main module are allowed; the winning
condition specifies how stopping affects the outcome. -/
structure Arena (M AP : Type*) [Finite M] [Finite AP] where
  /-- The initial module, which is never invoked by a call. -/
  main : M
  /-- The node type of each module. -/
  Node : M → Type
  /-- The call boxes of each module. -/
  Box : M → Type
  /-- The set of nodes in each module is finite. -/
  finite_node : ∀ m, Finite (Node m)
  /-- The set of boxes in each module is finite. -/
  finite_box : ∀ m, Finite (Box m)
  /-- The module called by a box. -/
  callee : ∀ m, Box m → M
  /-- The initial module cannot be called. -/
  callee_ne_main : ∀ m b, callee m b ≠ main
  /-- The unique entry node of each module. -/
  entry : ∀ m, Node m
  /-- The exit nodes of each module, possibly empty. -/
  exits : ∀ m, Set (Node m)
  /-- Local transitions from a node or a return to a node or a call. -/
  edge : ∀ m,
    Node m ⊕ (Σ b : Box m, {x : Node (callee m b) // x ∈ exits (callee m b)}) →
    Node m ⊕ Box m → Prop
  /-- Local transitions never enter a module at its entry. -/
  no_edge_to_entry : ∀ m s, ¬ edge m s (.inl (entry m))
  /-- Exit nodes have no local outgoing transitions. -/
  no_edge_from_exit : ∀ m x, x ∈ exits m → ∀ d, ¬ edge m (.inl x) d
  /-- A return cannot immediately be followed by a call. -/
  no_call_from_return : ∀ m r b, ¬ edge m (.inr r) (.inr b)
  /-- The owner of a node. The value at an exit is unused. -/
  nodeOwner : ∀ m, Node m → Bool
  /-- The owner of a return, given its box and the exit of the callee. -/
  returnOwner : ∀ m b, {x : Node (callee m b) // x ∈ exits (callee m b)} → Bool
  /-- The atomic propositions at a node. -/
  nodeLabel : ∀ m, Node m → Set AP
  /-- The atomic propositions on the call through a box. -/
  callLabel : ∀ m, Box m → Set AP
  /-- The atomic propositions when a box returns at a particular exit. -/
  returnLabel : ∀ m b, {x : Node (callee m b) // x ∈ exits (callee m b)} → Set AP

namespace Arena

universe u v

variable {M : Type u} {AP : Type v} [Finite M] [Finite AP] (G : Arena M AP)

/-- A return to a given module records the caller's box and the exit actually taken. -/
abbrev Return (m : M) := Σ b : G.Box m, {x : G.Node (G.callee m b) // x ∈ G.exits (G.callee m b)}

/-- The node and return vertices, which can be sources of local transitions. -/
abbrev Source (m : M) := G.Node m ⊕ G.Return m

/-- The node and call vertices, which can be targets of local transitions. -/
abbrev Target (m : M) := G.Node m ⊕ G.Box m

/-- A local vertex is a node, a call to a box, or a return through a box at an exit. -/
inductive Vertex (m : M) where
  | node (x : G.Node m)
  | call (b : G.Box m)
  | ret (r : G.Return m)

/-- Interpret a local transition source as a vertex. -/
def sourceVertex {m : M} : G.Source m → G.Vertex m
  | .inl x => .node x
  | .inr r => .ret r

/-- Interpret a local transition target as a vertex. -/
def targetVertex {m : M} : G.Target m → G.Vertex m
  | .inl x => .node x
  | .inr b => .call b

/-- A source is controlled by the given player if it is their node other than an exit, or
one of their return positions. `false` denotes player 0. -/
def Controlled (m : M) (p : Bool) : G.Source m → Prop
  | .inl x => x ∉ G.exits m ∧ G.nodeOwner m x = p
  | .inr r => G.returnOwner m r.1 r.2 = p

/-- The label of a vertex includes all atomic propositions assigned to its node, call or return. -/
def label {m : M} : G.Vertex m → Set AP
  | .node x => G.nodeLabel m x
  | .call b => G.callLabel m b
  | .ret r => G.returnLabel m r.1 r.2

/-- The suspended caller activations. A frame stores the call box and the caller's earlier
vertices in reverse order, including the call itself. The index is the currently active module. -/
inductive Stack : M → Type u where
  | bottom : Stack G.main
  | push {m : M} (rest : Stack m) (box : G.Box m) (past : List (G.Vertex m)) :
      Stack (G.callee m box)

/-- A global configuration with an indexed stack, the current vertex, and the reverse list of
previous vertices of this activation alone. -/
structure Activation (m : M) where
  stack : G.Stack m
  past : List (G.Vertex m)
  vertex : G.Vertex m

/-- A global configuration with its active module. -/
abbrev State := Σ m : M, G.Activation m

/-- The empty stack at the entry of the main module, before any local moves. -/
def initial : G.State := ⟨G.main, .bottom, [], .node (G.entry G.main)⟩

/-- One step, filtered by a predicate on local choices. `allow` sees only the current module,
its earlier vertices in chronological order, and the source and target of the proposed move.
Calling and returning are automatic, not player choices. -/
inductive StepWith (allow : ∀ m, List (G.Vertex m) → G.Source m → G.Target m → Prop) :
    G.State → G.State → Prop where
  | move {m : M} {s : G.Stack m} {h : List (G.Vertex m)} {u : G.Source m} {v : G.Target m}
      (edge : G.edge m u v) (allowed : allow m h.reverse u v) :
      StepWith allow ⟨m, s, h, G.sourceVertex u⟩ ⟨m, s, G.sourceVertex u :: h, G.targetVertex v⟩
  | call {m : M} {s : G.Stack m} {h : List (G.Vertex m)} {b : G.Box m} :
      StepWith allow ⟨m, s, h, .call b⟩
        ⟨G.callee m b, .push s b (.call b :: h), [], .node (G.entry (G.callee m b))⟩
  | ret {m : M} {s : G.Stack m} {h : List (G.Vertex m)} {b : G.Box m}
      {calleePast : List (G.Vertex (G.callee m b))}
      (exit : {x : G.Node (G.callee m b) // x ∈ G.exits (G.callee m b)}) :
      StepWith allow ⟨G.callee m b, .push s b h, calleePast, .node exit.val⟩
        ⟨m, s, h, .ret ⟨b, exit⟩⟩

/-- An unrestricted legal step of a recursive game graph. -/
abbrev Step : G.State → G.State → Prop := G.StepWith fun _ _ _ _ => True

/-- An infinite play starts at the main entry and uses a legal step each time. -/
def IsPlay (π : ωSequence G.State) : Prop :=
  π 0 = G.initial ∧ ∀ i, G.Step (π i) (π (i + 1))

/-- A strategy sees only the current activation's history and source, not the stack or prior
invocations. It chooses at a controlled source only if some local move is legal. -/
structure ModularStrategy (p : Bool) where
  /-- Given earlier local vertices from oldest to newest and evidence that a move is available,
  choose a legal target. -/
  choose : ∀ m, List (G.Vertex m) → (u : G.Source m) → G.Controlled m p u →
    (∃ v, G.edge m u v) → {v : G.Target m // G.edge m u v}

/-- Every arena admits a modular strategy for either player, even if it contains sinks. -/
theorem nonempty_modularStrategy (p : Bool) : Nonempty (G.ModularStrategy p) :=
  ⟨⟨fun _ _ _ _ available => ⟨Classical.choose available, Classical.choose_spec available⟩⟩⟩

/-- A legal local move agrees with the strategy whenever its player owns the source. -/
def Consistent {p : Bool} (σ : G.ModularStrategy p) (m : M) (h : List (G.Vertex m))
    (u : G.Source m) (v : G.Target m) : Prop :=
  ∀ (legal : G.edge m u v) (own : G.Controlled m p u), v = (σ.choose m h u own ⟨v, legal⟩).val

/-- A sequence conforms if it starts at the main entry, every consecutive pair is a legal step,
and each local move owned by the strategy's player follows its activation-history decision. -/
def Conforms {p : Bool} (σ : G.ModularStrategy p) (π : ωSequence G.State) : Prop :=
  π 0 = G.initial ∧ ∀ i, G.StepWith (G.Consistent σ) (π i) (π (i + 1))

/-- Forget a step's local-choice restriction while retaining the same endpoints. -/
theorem StepWith.toStep {allow : ∀ m, List (G.Vertex m) → G.Source m → G.Target m → Prop}
    {s t : G.State} (h : G.StepWith allow s t) : G.Step s t := by
  cases h with
  | move edge _ => exact .move edge trivial
  | call => exact .call
  | ret exit => exact .ret exit

/-- Forgetting the restrictions on local choices yields an ordinary play. -/
theorem Conforms.isPlay {p : Bool} {σ : G.ModularStrategy p} {π : ωSequence G.State}
    (h : G.Conforms σ π) : G.IsPlay π :=
  ⟨h.1, fun i => (h.2 i).toStep⟩

/-- The word of a play reads the labels of all its vertices, including calls and returns. -/
def word (π : ωSequence G.State) : ωSequence (Set AP) :=
  π.map fun s => G.label s.2.vertex

/-- The states reached by finite conforming play prefixes, including the initial state. -/
def Reaches {p : Bool} (σ : G.ModularStrategy p) : G.State → Prop :=
  Relation.ReflTransGen (G.StepWith (G.Consistent σ)) G.initial

/-- Every finite conforming prefix admits a further conforming step. Equivalently, every
maximal conforming play is infinite. -/
def NeverStops {p : Bool} (σ : G.ModularStrategy p) : Prop :=
  ∀ s, G.Reaches σ s → ∃ t, G.StepWith (G.Consistent σ) s t

/-- A player-0 strategy wins if no conforming play stops after finitely many steps and the
label word of every conforming infinite play belongs to `L`. A finite maximal play loses for
player 0, regardless of who owns its last position. -/
def IsWinning (L : ωLanguage (Set AP)) (σ : G.ModularStrategy false) : Prop :=
  G.NeverStops σ ∧ ∀ π : ωSequence G.State, G.Conforms σ π → G.word π ∈ L

/-- The modular game problem asks for a winning modular strategy of player 0. -/
def HasWinningStrategy (L : ωLanguage (Set AP)) : Prop :=
  ∃ σ : G.ModularStrategy false, G.IsWinning L σ

end Arena

end Cslib.Games.ModularRecursive
