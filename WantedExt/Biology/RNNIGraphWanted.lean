/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # RNNI graph of ranked phylogenetic trees -/

@[expose] public section

namespace WantedExt.Biology.RNNIGraphWanted

/-- A cluster sequence `C` is the cluster representation of a ranked phylogenetic tree on
`n` leaves: leaves are labelled by `Fin n` and `C t` is the set of leaves below the internal
node of rank `t.val + 1`. Every cluster is the disjoint union of two nonempty blocks, each
a singleton leaf or an earlier cluster (children have strictly smaller rank than their
parent); clusters are laminar; distinct ranks give distinct clusters; and every cluster
sits below a cluster containing all leaves (the root). -/
def IsRankedClusters (n : ℕ) (C : Fin (n - 1) → Finset (Fin n)) : Prop :=
  (∀ t, ∃ A B : Finset (Fin n), Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ C t = A ∪ B ∧
    ((∃ a : Fin n, A = {a}) ∨ ∃ s : Fin (n - 1), s < t ∧ A = C s) ∧
    ((∃ a : Fin n, B = {a}) ∨ ∃ s : Fin (n - 1), s < t ∧ B = C s)) ∧
  (∀ s t, C s ⊆ C t ∨ C t ⊆ C s ∨ Disjoint (C s) (C t)) ∧
  (∀ s t, C s = C t → s = t) ∧
  ∀ s, ∃ t, C s ⊆ C t ∧ C t = Finset.univ

/-- A ranked phylogenetic tree on `n` leaves, recorded by its cluster representation
`[C_1, …, C_{n-1}]`: `clusters t` is the set of leaves below the internal node of rank
`t.val + 1`. Leaves are labelled bijectively by `Fin n` and internal-node ranks are
`1, …, n - 1` with the heap property via `IsRankedClusters`; equality of cluster
sequences is tree identity. -/
structure RankedTree (n : ℕ) where
  /-- The cluster representation: `clusters t` is the leaf set below rank `t.val + 1`. -/
  clusters : Fin (n - 1) → Finset (Fin n)
  /-- The sequence satisfies the ranked-tree conditions. -/
  valid : IsRankedClusters n clusters

/-- A rank move exchanges the ranks of the internal nodes of consecutive ranks when they are
not joined by an edge: for consecutive ranks this means their clusters are disjoint, so `R`
is obtained from `T` by transposing two adjacent disjoint clusters. -/
def RankMove {n : ℕ} (T R : RankedTree n) : Prop :=
  ∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
    Disjoint (T.clusters i) (T.clusters j) ∧
    R.clusters = fun x => T.clusters ((Equiv.swap i j) x)

/-- A block below rank `i.val + 1`: a singleton leaf or the cluster of a smaller rank.
These are the leaf sets of the subtrees available when the rank-`i` node forms. -/
def IsBlock {n : ℕ} (T : RankedTree n) (i : Fin (n - 1)) (X : Finset (Fin n)) : Prop :=
  (∃ a : Fin n, X = {a}) ∨ ∃ s : Fin (n - 1), s < i ∧ X = T.clusters s

/-- An NNI move on an edge joining internal nodes of consecutive ranks: both trees have the
edge (strictly nested clusters at consecutive ranks), agree everywhere except possibly at
the lower rank, differ there, and split the same parent cluster into the same three blocks,
i.e. contracting the edge in each gives the same non-binary tree. -/
def NNIMove {n : ℕ} (T R : RankedTree n) : Prop :=
  ∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
    T.clusters i ⊂ T.clusters j ∧
    R.clusters i ⊂ R.clusters j ∧
    T.clusters i ≠ R.clusters i ∧
    (∀ k, k ≠ i → T.clusters k = R.clusters k) ∧
    ∃ A B D A' B' D' : Finset (Fin n),
      T.clusters i = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      T.clusters j = A ∪ B ∪ D ∧ Disjoint (A ∪ B) D ∧ D.Nonempty ∧
      IsBlock T i A ∧ IsBlock T i B ∧ IsBlock T i D ∧
      R.clusters i = A' ∪ B' ∧ Disjoint A' B' ∧ A'.Nonempty ∧ B'.Nonempty ∧
      R.clusters j = A' ∪ B' ∪ D' ∧ Disjoint (A' ∪ B') D' ∧ D'.Nonempty ∧
      IsBlock R i A' ∧ IsBlock R i B' ∧ IsBlock R i D' ∧
      ({A, B, D} : Finset (Finset (Fin n))) = {A', B', D'}

/-- Total weight of a walk for a vertex-pair weight function: the sum of `w` over the
consecutive vertices of the walk. -/
def walkWeight {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) {u v : V} :
    G.Walk u v → ℝ
  | .nil' _ => 0
  | .cons' a b _ _ p => w a b + walkWeight G w p

/-- The RNNI graph data over ranked trees on `n` leaves: the graph whose edges are the rank
and NNI moves, the edge weights (`ρ` for rank moves, `1` for NNI moves) and the RNNI
distance (least total walk weight), with the source's background facts that the graph is
connected and that there are `(n - 1)! * n! / 2 ^ (n - 1)` ranked trees. -/
structure RNNIGraphData (n : ℕ) (ρ : ℝ) where
  /-- The graph on ranked trees: edges are exactly the rank and NNI moves. -/
  graph : SimpleGraph (RankedTree n)
  /-- Edge weights on ordered pairs: `ρ` on rank moves, `1` on NNI moves. -/
  weight : RankedTree n → RankedTree n → ℝ
  /-- The RNNI distance: least total weight of a joining walk. -/
  dist : RankedTree n → RankedTree n → ℝ
  /-- Adjacency is exactly the two move relations. -/
  adj_iff : ∀ T R : RankedTree n, graph.Adj T R ↔ RankMove T R ∨ NNIMove T R
  /-- Rank moves have weight `ρ`. -/
  weight_rank : ∀ T R : RankedTree n, RankMove T R → weight T R = ρ
  /-- NNI moves have weight `1`. -/
  weight_nni : ∀ T R : RankedTree n, NNIMove T R → weight T R = 1
  /-- The distance is the infimum of total weights of joining walks. -/
  dist_eq : ∀ T R : RankedTree n,
    dist T R = sInf {c : ℝ | ∃ p : graph.Walk T R, walkWeight graph weight p = c}
  /-- The RNNI graph is connected. -/
  connected : graph.Connected
  /-- There are `(n - 1)! * n! / 2 ^ (n - 1)` ranked trees on `n` leaves. -/
  card_eq : Nat.card (RankedTree n) =
    Nat.factorial (n - 1) * Nat.factorial n / 2 ^ (n - 1)

/-- **RNNI graph of ranked phylogenetic trees** (Collienne–Gavryushkin 2021, section
"Definitions and background results"). For a real `ρ ≥ 0`, `RNNI(ρ)` is the graph whose
vertices are the ranked trees on `n` leaves: rooted binary trees with leaves labelled
bijectively by `Fin n` and internal nodes ranked bijectively `1, …, n - 1` so that children
have strictly smaller rank than their parent (`RankedTree`, recorded by its cluster
representation, which determines the tree). Two trees are adjacent when one is obtained
from the other by a rank move (exchanging the ranks of consecutively ranked nodes not
joined by an edge, of weight `ρ`) or an NNI move on an edge joining consecutively ranked
nodes (contracting the edge in each gives the same non-binary tree, of weight `1`). The
RNNI distance is the minimum total weight of a joining path. `RNNI(1)` is the unweighted
graph (all weights `1`) and is connected; there are `(n - 1)! * n! / 2 ^ (n - 1)` ranked
trees on `n` leaves. Trees have `n ≥ 1` leaves: `hn` excludes the degenerate `n = 0` case,
whose empty cluster sequence is not a rooted binary tree.

Source: L. Collienne and A. Gavryushkin, "Computing nearest neighbour interchange
distances between ranked phylogenetic trees", Journal of Mathematical Biology 82 (2021),
article 8, https://doi.org/10.1007/s00285-021-01567-5 (PMC7835203; section "Definitions
and background results"). -/
public def_wanted rnniGraph (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hn : 1 ≤ n) : RNNIGraphData n ρ

end WantedExt.Biology.RNNIGraphWanted
