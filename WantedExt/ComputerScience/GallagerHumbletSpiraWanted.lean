/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.MinimumOutgoingEdge
public import CSLibExt.Algorithms.Lean.Graph.Prim.Correctness
public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Log

/-!
# Gallager–Humblet–Spira fragment invariants and progress

This is an atomic fragment model: testing an internal edge, absorption, and a mutual
equal-level merge are completed actions. Message exchanges implementing those actions are
abstracted away. Fragments are the connected components of the branch graph.

`ScheduledExecution` uses the computation events of an admissible message-passing execution
as a fair schedule of fragment actions. It requires a scheduled fragment to take an enabled
action, and allows it to idle when none is enabled. This is a scheduling abstraction, rather
than a definition of the message-level GHS implementation.

The existing minimum-outgoing-edge and minimum-spanning-tree predicates are used unchanged.
`Cslib.Algorithms.Lean.Prim.prim_minimum_spanningTree` supplies the spanning-tree existence
prerequisite; distinct edge weights additionally give uniqueness.
-/

@[expose] public section

namespace Cslib.Distributed.GallagerHumbletSpira

open Cslib.Algorithms.Lean.MinimumSpanningTree
open Cslib.Distributed.AsyncMessagePassing

/-- Branch edges, rejected edges, and the fragment level recorded at each vertex. -/
structure State {V : Type*} (G : SimpleGraph V) where
  branch : SimpleGraph V
  rejected : Set G.edgeSet
  level : V → ℕ

/-- The fragment of `u` in state `s`: the vertices joined to `u` by a path of branch edges (its
connected component in the branch graph); a vertex with no branch edge is its own singleton
fragment. -/
def State.fragment {V : Type*} {G : SimpleGraph V} (s : State G) (u : V) : Set V :=
  {v | s.branch.Reachable u v}

/-- Initially every vertex is a level-zero singleton and every edge is basic. -/
def initial {V : Type*} (G : SimpleGraph V) : State G :=
  ⟨⊥, ∅, fun _ => 0⟩

/-- The fragment model halts when there is one fragment, hence no outgoing edge. -/
def State.Halted {V : Type*} {G : SimpleGraph V} (s : State G) : Prop :=
  s.branch.Connected

/-- While the model has not halted, an internal basic edge uv (both endpoints in one fragment,
neither a branch edge nor rejected) can be rejected after a same-fragment test. -/
def CanReject {V : Type*} {G : SimpleGraph V} (s : State G)
    (u v : V) (h : G.Adj u v) : Prop :=
  ¬s.Halted ∧ s.branch.Reachable u v ∧ ¬s.branch.Adj u v ∧
    (⟨s(u, v), h⟩ : G.edgeSet) ∉ s.rejected

/-- While the model has not halted, the edge uv, not rejected, is a minimum-weight outgoing edge
(for `w`) of u's fragment, and either u's level is below v's (u's fragment is absorbed into
v's), or the levels are equal and uv is also a minimum-weight outgoing edge of v's fragment (the
two fragments merge). -/
def CanJoin {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) (u v : V) (h : G.Adj u v) : Prop :=
  ¬s.Halted ∧ ¬s.branch.Reachable u v ∧
    (⟨s(u, v), h⟩ : G.edgeSet) ∉ s.rejected ∧
    IsMinimumOutgoingEdge w (s.fragment u) ⟨s(u, v), h⟩ ∧
    (s.level u < s.level v ∨
      s.level u = s.level v ∧
        IsMinimumOutgoingEdge w (s.fragment v) ⟨s(u, v), h⟩)

/-- Rejection changes only the status of the tested edge. -/
def reject {V : Type*} {G : SimpleGraph V} (s : State G)
    (u v : V) (h : G.Adj u v) : State G :=
  { s with rejected := insert ⟨s(u, v), h⟩ s.rejected }

/-- Add the connecting branch edge; equal levels increment, absorption keeps the higher level. -/
noncomputable def join {V : Type*} {G : SimpleGraph V} (s : State G)
    (u v : V) : State G := by
  classical
  exact {
    branch := s.branch ⊔ SimpleGraph.edge u v
    rejected := s.rejected
    level := fun x => if x ∈ s.fragment u ∪ s.fragment v then
      if s.level u = s.level v then s.level u + 1 else max (s.level u) (s.level v)
      else s.level x }

/-- One completed action initiated by the fragment containing the scheduled vertex. -/
def StepAt {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) (p : V) (t : State G) : Prop :=
  ∃ (u v : V) (h : G.Adj u v), p ∈ s.fragment u ∧
    ((CanReject s u v h ∧ t = reject s u v h) ∨
      (CanJoin w s u v h ∧ t = join s u v))

/-- Reachability is generated solely by the initial state and completed protocol actions. -/
def Reachable {V : Type*} [Finite V] {G : SimpleGraph V} (w : G.edgeSet → ℝ)
    (s : State G) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ p, StepAt w a p b) (initial G) s

/-- The state sequence starts at the initial state. At a computation event of p, the fragment of
p takes one enabled action, or the state stays unchanged if none is enabled; delivery events
leave the state unchanged. -/
def ScheduledExecution {V M : Type*} [Finite V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ) (ss : ℕ → State G) (es : ℕ → Event V M) : Prop :=
  ss 0 = initial G ∧ ∀ k,
    ((es k).delivered = 0 →
      StepAt w (ss k) (es k).proc (ss (k + 1)) ∨
        ((¬∃ t, StepAt w (ss k) (es k).proc t) ∧ ss (k + 1) = ss k)) ∧
    ((es k).delivered ≠ 0 → ss (k + 1) = ss k)

/-- **GHS fragment invariants, progress, and completion.** On a finite nonempty connected
graph with distinct real weights on its actual unordered edges, there is a unique minimum
spanning tree. Every reachable branch graph lies in that tree and is acyclic; its fragments
induce trees, rejected edges are internal nonbranch chords and are not minimum outgoing
edges of any current fragment, and levels are constant on fragments. A level-`ℓ` fragment
has at least `2 ^ ℓ` vertices, and `ℓ ≤ Nat.log 2 (Fintype.card V)` explicitly.

Every non-halted reachable state permits an absorption or mutual equal-level merge along a
minimum outgoing edge. From every reachable state a halted state is reachable. Every atomic
fragment execution scheduled by the computation events of an admissible asynchronous
execution eventually stays halted with its branch graph equal to the unique MST. Admissibility
ensures each vertex is scheduled infinitely often; the atomic scheduling rule is stated in
`ScheduledExecution`, without assuming progress or termination. The singleton graph is
initially halted. This theorem concerns completed fragment actions, not a refinement proof
for the message-level implementation.

Source: Robert G. Gallager, Pierre A. Humblet, and Philip M. Spira,
*A Distributed Algorithm for Minimum-Weight Spanning Trees*, ACM Transactions on Programming
Languages and Systems 5(1), 66–77 (1983), §2 (fragments, merging and absorption) and §3. -/
theorem_wanted invariants_and_progress {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (w : G.edgeSet → ℝ) (hG : G.Connected)
    (hdistinct : Function.Injective w) :
    ∃ T : SimpleGraph V, IsMinimumSpanningTree w T ∧
      (∀ U : SimpleGraph V, IsMinimumSpanningTree w U → U = T) ∧
      (∀ s : State G, Reachable w s →
        s.branch ≤ T ∧ s.branch.IsAcyclic ∧
        (∀ u : V, (s.branch.induce (s.fragment u)).IsTree) ∧
        (∀ (u v : V) (h : G.Adj u v),
          (⟨s(u, v), h⟩ : G.edgeSet) ∈ s.rejected →
            s.branch.Reachable u v ∧ ¬s.branch.Adj u v ∧
              ∀ x : V, ¬IsMinimumOutgoingEdge w (s.fragment x) ⟨s(u, v), h⟩) ∧
        (∀ u v : V, v ∈ s.fragment u → s.level v = s.level u) ∧
        (∀ u : V, 2 ^ s.level u ≤ (s.fragment u).ncard) ∧
        (∀ u : V, s.level u ≤ Nat.log 2 (Fintype.card V)) ∧
        (¬s.Halted → ∃ (u v : V) (h : G.Adj u v), CanJoin w s u v h) ∧
        (s.Halted → s.branch = T) ∧
        (∃ t : State G,
          Relation.ReflTransGen (fun a b => ∃ p, StepAt w a p b) s t ∧
            t.Halted ∧ t.branch = T)) ∧
      (∀ (Q M : Type) [DecidableEq M] (D : Digraph V) (π : Protocol D Q M)
        (Cs : ℕ → Config V Q M) (es : ℕ → Event V M) (ss : ℕ → State G),
        π.IsAdmissible Cs es → ScheduledExecution w ss es →
          ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ss k).Halted ∧ (ss k).branch = T)

end Cslib.Distributed.GallagerHumbletSpira
