/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Sharp lower bound on the trees displayed by a tree-child network -/

@[expose] public section

namespace WantedExt.Biology.TreeChildDisplayBoundWanted

/-- A **rooted binary phylogenetic network** on the leaf set `Fin n` (source,
Section 2): a rooted acyclic digraph without parallel arcs whose root has
in-degree zero and out-degree two, whose out-degree-zero vertices are the
leaves, and whose other vertices are tree vertices (in-degree one, out-degree
two) or reticulations (in-degree two, out-degree one). Arcs are ordered pairs of
vertices, so the absence of parallel arcs is automatic. The vertex type is
finite, and a network on one leaf may consist of the single leaf vertex. -/
structure PhyloNetwork (n : ℕ) (V : Type*) [Finite V] [DecidableEq V] where
  /-- The leaf labelled by each taxon. -/
  leaf : Fin n → V
  /-- Distinct taxa label distinct leaves. -/
  leaf_injective : Function.Injective leaf
  /-- The root. -/
  root : V
  /-- `Adj u v` when an arc runs from `u` to `v`. -/
  Adj : V → V → Prop
  /-- The root has in-degree zero. -/
  indeg_root : Nat.card {u // Adj u root} = 0
  /-- The root has out-degree two, except that a network on one leaf may
  consist of the single leaf vertex. -/
  outdeg_root : Nat.card {w // Adj root w} = 2 ∨ (n = 1 ∧ ∀ v : V, v = root)
  /-- The vertices of out-degree zero are exactly the leaves. -/
  leaf_iff_outdeg_eq_zero :
    ∀ v : V, (∃ x : Fin n, leaf x = v) ↔ Nat.card {w // Adj v w} = 0
  /-- Every other vertex is a leaf, a tree vertex or a reticulation. -/
  degree_cases : ∀ v : V, v ≠ root →
    (Nat.card {u // Adj u v} = 1 ∧ Nat.card {w // Adj v w} = 0) ∨
      (Nat.card {u // Adj u v} = 1 ∧ Nat.card {w // Adj v w} = 2) ∨
      (Nat.card {u // Adj u v} = 2 ∧ Nat.card {w // Adj v w} = 1)
  /-- There is no directed cycle. -/
  acyclic : ∀ v : V, ¬ Relation.TransGen Adj v v

namespace PhyloNetwork

/-- A vertex is a **leaf** when it is labelled by a taxon. -/
def IsLeaf {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (v : V) : Prop :=
  ∃ x : Fin n, N.leaf x = v

/-- A **tree vertex** has in-degree one and out-degree two. -/
def IsTreeVertex {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (v : V) : Prop :=
  Nat.card {u // N.Adj u v} = 1 ∧ Nat.card {w // N.Adj v w} = 2

/-- A **reticulation** has in-degree two and out-degree one. -/
def IsReticulation {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (v : V) : Prop :=
  Nat.card {u // N.Adj u v} = 2 ∧ Nat.card {w // N.Adj v w} = 1

/-- A network is **tree-child** when every non-leaf vertex has a child that is
a tree vertex or a leaf. -/
def IsTreeChild {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) : Prop :=
  ∀ v : V, ¬ N.IsLeaf v →
    ∃ w : V, N.Adj v w ∧ (N.IsTreeVertex w ∨ N.IsLeaf w)

/-- The number of reticulations. -/
noncomputable def numReticulations {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) : ℕ :=
  Nat.card {v // N.IsReticulation v}

/-- Adjacency in the underlying undirected graph. -/
def UAdj {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (u v : V) : Prop :=
  N.Adj u v ∨ N.Adj v u

/-- The network has an **underlying 3-cycle**: its underlying undirected graph
has a cycle of length three, i.e. a triangle on three distinct vertices. -/
def HasUnderlying3Cycle {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) : Prop :=
  ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    N.UAdj u v ∧ N.UAdj v w ∧ N.UAdj u w

/-- A choice of one incoming arc at each reticulation. -/
abbrev RetChoice {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) :=
  (r : {v : V // N.IsReticulation v}) → {u : V // N.Adj u r.val}

/-- The arcs kept by an embedding: every tree arc and, at each reticulation,
exactly the chosen incoming arc. -/
def keptAdj {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (c : N.RetChoice) (u v : V) : Prop :=
  N.Adj u v ∧
    (¬ N.IsReticulation v ∨ ∃ h : N.IsReticulation v, (c ⟨v, h⟩).val = u)

/-- The leaves below `w` in the embedding given by `c`: the leaf descendants
of `w` along kept arcs. -/
noncomputable def descLeaves {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (c : N.RetChoice) (w : V) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x : Fin n =>
    Relation.ReflTransGen (N.keptAdj c) w (N.leaf x))

/-- The cluster set of the tree displayed via `c`: the descendant leaf sets of
all vertices. -/
noncomputable def clustersOf {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (c : N.RetChoice) : Finset (Finset (Fin n)) := by
  classical
  exact
    letI := Fintype.ofFinite V
    Finset.univ.image (fun w : V => N.descLeaves c w)

/-- The set `T(N)` of displayed trees, each identified with its cluster
hierarchy: the distinct cluster sets `clustersOf c` over all choices `c` of
reticulation arcs. -/
noncomputable def displayedTrees {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact
    letI := Fintype.ofFinite V
    Finset.univ.image (fun c : N.RetChoice => N.clustersOf c)

/-- A vertex set is connected in the underlying undirected sense when any two
of its vertices are joined by a path staying inside it. -/
def ConnSet {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S,
    Relation.ReflTransGen (fun a b : V => N.UAdj a b ∧ b ∈ S) u v

/-- A **non-trivial 2-connected component**: a maximal vertex set with at least
three vertices that is connected and stays connected after deleting any single
vertex. -/
def IsNontrivial2CC {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ N.ConnSet S ∧ (∀ x ∈ S, N.ConnSet (S.erase x)) ∧
    ∀ T : Finset V, S ⊆ T → N.ConnSet T →
      (∀ x ∈ T, N.ConnSet (T.erase x)) → T = S

/-- The arc set of the **core** (non-pendant arcs) of a 2-tight caterpillar
ladder (source, Section 2): vertices `0, 1, 2, 3` are the tree
vertices `u₁, u₂, u'₁, u'₂` and `4, 5` the reticulations `v₁, v₂`; the arcs are
the spine `(u'₂, u'₁), (u'₁, u₂), (u₂, u₁)` and the rungs
`(u'₁, v₁), (u₁, v₁), (u'₂, v₂), (u₂, v₂)`. -/
def core2Arcs : Finset (Fin 6 × Fin 6) :=
  {(3, 2), (2, 1), (1, 0), (2, 4), (0, 4), (3, 5), (1, 5)}

/-- The arc set of the **core** (non-pendant arcs) of a 3-tight caterpillar
ladder (source, Section 2): vertices `0, 1, 2, 3, 4, 5` are the tree vertices
`u₁, u₂, u₃, u'₁, u'₂, u'₃` and `6, 7, 8` the reticulations `v₁, v₂, v₃`; the
arcs are the spine `(u'₃, u'₂), (u'₂, u₃), (u₃, u'₁), (u'₁, u₂), (u₂, u₁)` and
the rungs `(u'ᵢ, vᵢ), (uᵢ, vᵢ)` for `i = 1, 2, 3`. -/
def core3Arcs : Finset (Fin 9 × Fin 9) :=
  {(5, 4), (4, 2), (2, 3), (3, 1), (1, 0), (3, 6), (0, 6), (4, 7), (1, 7),
    (5, 8), (2, 8)}

/-- A vertex set **is the core of a 2-tight caterpillar ladder** when its
induced subnetwork is isomorphic, as a digraph, to `core2Arcs`. -/
def IsCore2 {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (S : Finset V) : Prop :=
  ∃ φ : ↥S → Fin 6, Function.Bijective φ ∧
    ∀ u v : ↥S, (N.Adj u.val v.val ↔ (φ u, φ v) ∈ core2Arcs)

/-- A vertex set **is the core of a 3-tight caterpillar ladder** when its
induced subnetwork is isomorphic, as a digraph, to `core3Arcs`. -/
def IsCore3 {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) (S : Finset V) : Prop :=
  ∃ φ : ↥S → Fin 9, Function.Bijective φ ∧
    ∀ u v : ↥S, (N.Adj u.val v.val ↔ (φ u, φ v) ∈ core3Arcs)

/-- A network with `k ≠ 1` reticulations is an **octopus** (source, Section 2):
if `k` is even, every non-trivial 2-connected component is the core of a
2-tight caterpillar ladder; if `k` is odd, exactly one non-trivial 2-connected
component is the core of a 3-tight caterpillar ladder and every other one is
the core of a 2-tight caterpillar ladder. -/
def IsOctopus {n : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    (N : PhyloNetwork n V) : Prop :=
  N.numReticulations ≠ 1 ∧
    ((Even N.numReticulations ∧
        ∀ S : Finset V, N.IsNontrivial2CC S → N.IsCore2 S) ∨
      (Odd N.numReticulations ∧
        ∃ S0 : Finset V, N.IsNontrivial2CC S0 ∧ N.IsCore3 S0 ∧
          (∀ S : Finset V, N.IsNontrivial2CC S → S ≠ S0 → N.IsCore2 S) ∧
          ∀ S : Finset V, N.IsNontrivial2CC S → N.IsCore3 S → S = S0))

end PhyloNetwork

/-- The even bound `t(n, k) = 2 ^ (k / 2)` for even `k` (source, Theorem 1.1). -/
noncomputable def evenBound (k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)

/-- The odd bound `t(n, k) = 3 / (2 * √2) * 2 ^ (k / 2)` for odd `k`
(source, Theorem 1.1). -/
noncomputable def oddBound (k : ℕ) : ℝ :=
  (3 : ℝ) / (2 * Real.sqrt 2) * (2 : ℝ) ^ ((k : ℝ) / 2)

/-- **Sharp lower bound on the number of trees displayed by a tree-child
network.** Let `N` be a rooted binary tree-child network with `n` leaves,
`k ≤ n - 1` reticulations and no underlying 3-cycles. Then `N` displays exactly
one tree if `k = 0` and exactly two if `k = 1`; for `k ≥ 2` the number of
displayed trees is at least `2 ^ (k / 2)` for even `k` and at least
`3 / (2 * √2) * 2 ^ (k / 2)` for odd `k`. For `k ≥ 2` these bounds are sharp:
equality holds if and only if `N` is an octopus.

Displayed trees up to leaf-preserving isomorphism are identified with their
cluster hierarchies, and the single-vertex network on one leaf is allowed, as
in the source. In a tree-child network, embeddings of displayed trees are exactly
the arc sets consisting of all tree arcs together with one chosen incoming arc per
reticulation (source, Section 2). Suppressing in-degree-one out-degree-one
vertices does not change the descendant leaf sets, so `clustersOf c` is the cluster
hierarchy of the displayed binary `X`-tree; rooted `X`-trees up to leaf-preserving
isomorphism are in bijection with their cluster sets, so the number of distinct
displayed trees is the number of distinct cluster sets arising from
reticulation-arc choices. A 2-connected component on fewer than three vertices is
a single edge, which the source calls trivial.

Source: C. Semple, K. Wicke, "A sharp lower bound for the number of
phylogenetic trees displayed by a tree-child network", Annals of Combinatorics
(2026), Theorem 1.1, https://doi.org/10.1007/s00026-026-00825-x
(preprint arXiv:2508.13414). -/
public theorem_wanted treeChild_displayBound {V : Type*} [Finite V] [DecidableEq V]
    (n k : ℕ) (N : PhyloNetwork n V) (hn : 1 ≤ n)
    (hk : N.numReticulations = k) (hkn : k ≤ n - 1) (htc : N.IsTreeChild)
    (h3 : ¬ N.HasUnderlying3Cycle) :
    (k = 0 → N.displayedTrees.card = 1) ∧
      (k = 1 → N.displayedTrees.card = 2) ∧
      (2 ≤ k → Even k → (N.displayedTrees.card : ℝ) ≥ evenBound k) ∧
      (2 ≤ k → Odd k → (N.displayedTrees.card : ℝ) ≥ oddBound k) ∧
      (2 ≤ k →
        ((((N.displayedTrees.card : ℝ) = evenBound k ∧ Even k) ∨
          ((N.displayedTrees.card : ℝ) = oddBound k ∧ Odd k)) ↔ N.IsOctopus))

end WantedExt.Biology.TreeChildDisplayBoundWanted
