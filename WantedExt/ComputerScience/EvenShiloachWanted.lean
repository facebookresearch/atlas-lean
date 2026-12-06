/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.EvenShiloach

/-- Replace levels beyond the depth cutoff by infinity. -/
def cutoff (depth : ℕ) (level : WithTop ℕ) : WithTop ℕ :=
  if level ≤ (depth : WithTop ℕ) then level else ⊤

/-- The bounded distance obtained from the existing breadth-first search. -/
def boundedDistance {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (vertex : V) : WithTop ℕ :=
  match (BreadthFirstSearch.bfs graph source).distance vertex with
  | none => ⊤
  | some distance => cutoff depth distance

/-- Levels and optional parents, including temporary propagation states. -/
structure TreeState (V : Type*) where
  level : V → WithTop ℕ
  parent : V → Option V

/-- A parent exists precisely off the root at a finite positive bounded level. -/
def ParentAt {V : Type*} (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (level : V → WithTop ℕ) (vertex : V) (parent : Option V) : Prop :=
  (parent = none ↔ vertex = source ∨ level vertex = ⊤) ∧
    ∀ neighbor, parent = some neighbor →
      ∃ distance : ℕ, 0 < distance ∧ distance ≤ depth ∧
        level vertex = (distance : WithTop ℕ) ∧ graph.Edge vertex neighbor ∧
        level neighbor + 1 = level vertex

/-- The shortest-distance and parent invariant at a completed update. -/
def IsTree {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ) (state : TreeState V) : Prop :=
  (∀ vertex, state.level vertex = boundedDistance graph source depth vertex) ∧
    ∀ vertex, ParentAt graph source depth state.level vertex (state.parent vertex)

/-- Delete the undirected edge, including all repeated entries in both directions. -/
def DeletesEdge {V : Type*} (before after : DirectedAdjacency V) (left right : V) : Prop :=
  ∀ u v, after.Edge u v ↔ before.Edge u v ∧
    ¬((u = left ∧ v = right) ∨ (u = right ∧ v = left))

/-- The minimum neighboring level plus one; an empty list has minimum infinity. -/
def neighborMinimum {V : Type*} (neighbors : List V) (level : V → WithTop ℕ) : WithTop ℕ :=
  neighbors.foldr (fun neighbor best => min (level neighbor + 1) best) ⊤

/-- The root stays at zero; other levels only increase and are clipped at the cutoff. -/
noncomputable def updatedLevel {V : Type*} (graph : DirectedAdjacency V) (source : V)
    (depth : ℕ) (level : V → WithTop ℕ) (vertex : V) : WithTop ℕ := by
  classical
  exact if vertex = source then 0 else
    max (level vertex) (cutoff depth (neighborMinimum (graph.adjacency vertex) level))

/-- A propagation state with its FIFO list of pending examinations. -/
structure Configuration (V : Type*) where
  tree : TreeState V
  pending : List V

/-- Examine one vertex, replace its parent, and notify its neighbors after a level change. -/
def Examine {V : Type*} (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (before after : Configuration V) : Prop :=
  ∃ vertex rest, before.pending = vertex :: rest ∧
    after.tree.level vertex = updatedLevel graph source depth before.tree.level vertex ∧
    ParentAt graph source depth after.tree.level vertex (after.tree.parent vertex) ∧
    (∀ other, other ≠ vertex → after.tree.level other = before.tree.level other ∧
      after.tree.parent other = before.tree.parent other) ∧
    ((after.tree.level vertex = before.tree.level vertex ∧ after.pending = rest) ∨
      (before.tree.level vertex < after.tree.level vertex ∧
        after.pending = rest ++ graph.adjacency vertex))

/-- A heap-free scan's trial level and index of the next neighbor to inspect. -/
structure ScanPosition where
  level : ℕ
  index : ℕ

/-- Advance past a failed candidate, or increase the level and restart an exhausted scan. -/
def ScanStep {V : Type*} (neighbors : List V) (level : V → WithTop ℕ) (depth : ℕ)
    (before after : ScanPosition) : Prop :=
  before.level ≤ depth ∧
    ((∃ neighbor, neighbors[before.index]? = some neighbor ∧
        level neighbor + 1 ≠ (before.level : WithTop ℕ) ∧
        after = ⟨before.level, before.index + 1⟩) ∨
      (before.index = neighbors.length ∧ after = ⟨before.level + 1, 0⟩))

/-- A scan stops at a preceding-level neighbor or just beyond the cutoff. -/
def ScanFinished {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (depth : ℕ) (position : ScanPosition) : Prop :=
  depth < position.level ∨
    (position.level ≤ depth ∧ ∃ neighbor, neighbors[position.index]? = some neighbor ∧
      level neighbor + 1 = (position.level : WithTop ℕ))

/-- The pointer's skipped prefix contains no current preceding-level candidate. -/
def PrefixScanned {V : Type*} (neighbors : List V) (level : V → WithTop ℕ)
    (distance index : ℕ) : Prop :=
  index ≤ neighbors.length ∧ ∀ j neighbor, j < index →
    neighbors[j]? = some neighbor → level neighbor + 1 ≠ (distance : WithTop ℕ)

/-- **Bounded-depth Even–Shiloach trees under edge deletion.** A finite undirected unweighted
 graph admits the bounded BFS distance and parent invariant, and examining a deleted edge's
 endpoints followed by neighbor notifications terminates and restores that invariant. Levels
 never decrease, the root stays at zero, and infinity includes both unreachable vertices and
 vertices past the cutoff, including when the cutoff is zero. Each finite nonroot examination
 replaces its parent even when its level does not change.

 The heap-free refinement holds at each reachable examination state: with neighboring levels
 fixed during that local scan, a pointer past already rejected candidates advances until it
 finds a preceding-level neighbor, or increments the level and restarts. Every completed scan
 gives the same clipped minimum-based update. Neighboring candidates are at least the stored
 finite level; the conclusion supplies this invariant rather than assuming exact distances
 during propagation. Adjacency enumeration supplies finiteness; symmetry makes edges undirected.

 Sources: Even and Shiloach, "An On-Line Edge-Deletion Problem", J. ACM 28(1) (1981);
 Henzinger, Krinninger and Nanongkai, arXiv:1512.08148 and arXiv:1308.0776, §2.2;
 King, "Fully Dynamic Algorithms for Maintaining All-Pairs Shortest Paths and Transitive
 Closure in Digraphs", FOCS (1999). -/
theorem_wanted bounded_depth_deletion_correct {V : Type*} [BEq V] [Hashable V] [LawfulBEq V]
    (graph : DirectedAdjacency V) (source : V) (depth : ℕ)
    (undirected : ∀ u v, graph.Edge u v → graph.Edge v u) :
    (∃ initial : TreeState V, IsTree graph source depth initial) ∧
    ∀ (deleted : DirectedAdjacency V) (left right : V),
      graph.Edge left right → DeletesEdge graph deleted left right →
      ∀ initial : TreeState V, IsTree graph source depth initial →
      let start : Configuration V := ⟨initial, [left, right]⟩
      Acc (fun after before => Examine deleted source depth before after) start ∧
      (∀ current : Configuration V,
        Relation.ReflTransGen (Examine deleted source depth) start current →
        ∃ final : Configuration V,
          Relation.ReflTransGen (Examine deleted source depth) current final ∧
          final.pending = [] ∧ IsTree deleted source depth final.tree) ∧
      (∀ final : Configuration V,
        Relation.ReflTransGen (Examine deleted source depth) start final →
        final.pending = [] → IsTree deleted source depth final.tree) ∧
      (∀ current : Configuration V,
        Relation.ReflTransGen (Examine deleted source depth) start current →
        current.tree.level source = 0 ∧
        (∀ vertex, initial.level vertex ≤ current.tree.level vertex ∧
          current.tree.level vertex ≤ boundedDistance deleted source depth vertex ∧
          (current.tree.level vertex = ⊤ ∨ current.tree.level vertex ≤ (depth : WithTop ℕ))) ∧
        ∀ vertex, vertex ≠ source →
          current.tree.level vertex ≤
            cutoff depth (neighborMinimum (deleted.adjacency vertex) current.tree.level) ∧
          ∀ distance index : ℕ, current.tree.level vertex = (distance : WithTop ℕ) →
            PrefixScanned (deleted.adjacency vertex) current.tree.level distance index →
            let scan := ScanStep (deleted.adjacency vertex) current.tree.level depth
            let finished := ScanFinished (deleted.adjacency vertex) current.tree.level depth
            (∃ position,
              Relation.ReflTransGen scan ⟨distance, index⟩ position ∧ finished position) ∧
            (∀ position, Relation.ReflTransGen scan ⟨distance, index⟩ position → finished position →
              cutoff depth position.level =
                updatedLevel deleted source depth current.tree.level vertex))

end Cslib.Algorithms.Lean.EvenShiloach
