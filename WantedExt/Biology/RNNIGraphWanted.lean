/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # RNNI graph of ranked phylogenetic trees -/

@[expose] public section

namespace WantedExt.Biology.RNNIGraphWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent

def clustersOf {n : ℕ} (h : RankedHistory n) : Fin (n - 1) → Finset (Fin n) :=
  fun i =>
    let s : Finset ℕ := (h i).1.map Fin.valEmbedding
    let bs := blocksAfter h i.val
    bs.getD (s.min.getD 0) ∅ ∪ bs.getD (s.max.getD 0) ∅

def RankMove {n : ℕ} (T R : RankedHistory n) : Prop :=
  ∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
    Disjoint (clustersOf T i) (clustersOf T j) ∧
    clustersOf R = fun x => clustersOf T ((Equiv.swap i j) x)

def IsBlock {n : ℕ} (T : RankedHistory n) (i : Fin (n - 1)) (X : Finset (Fin n)) : Prop :=
  (∃ a : Fin n, X = {a}) ∨ ∃ s : Fin (n - 1), s < i ∧ X = clustersOf T s

def NNIMove {n : ℕ} (T R : RankedHistory n) : Prop :=
  ∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
    clustersOf T i ⊂ clustersOf T j ∧
    clustersOf R i ⊂ clustersOf R j ∧
    clustersOf T i ≠ clustersOf R i ∧
    (∀ k, k ≠ i → clustersOf T k = clustersOf R k) ∧
    ∃ A B D A' B' D' : Finset (Fin n),
      clustersOf T i = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      clustersOf T j = A ∪ B ∪ D ∧ Disjoint (A ∪ B) D ∧ D.Nonempty ∧
      IsBlock T i A ∧ IsBlock T i B ∧ IsBlock T i D ∧
      clustersOf R i = A' ∪ B' ∧ Disjoint A' B' ∧ A'.Nonempty ∧ B'.Nonempty ∧
      clustersOf R j = A' ∪ B' ∪ D' ∧ Disjoint (A' ∪ B') D' ∧ D'.Nonempty ∧
      IsBlock R i A' ∧ IsBlock R i B' ∧ IsBlock R i D' ∧
      ({A, B, D} : Finset (Finset (Fin n))) = {A', B', D'}

def walkWeight {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) {u v : V} :
    G.Walk u v → ℝ
  | .nil' _ => 0
  | .cons' a b _ _ p => w a b + walkWeight G w p

structure RNNIGraphData (n : ℕ) (ρ : ℝ) where
  /-- The graph on ranked trees: edges are exactly the rank and NNI moves. -/
  graph : SimpleGraph (RankedHistory n)
  /-- Edge weights on ordered pairs: `ρ` on rank moves, `1` on NNI moves. -/
  weight : RankedHistory n → RankedHistory n → ℝ
  /-- The RNNI distance: infimum of total weights of joining walks. -/
  dist : RankedHistory n → RankedHistory n → ℝ
  /-- Adjacency is exactly the two move relations. -/
  adj_iff : ∀ T R : RankedHistory n, graph.Adj T R ↔ RankMove T R ∨ NNIMove T R
  /-- Rank moves have weight `ρ`. -/
  weight_rank : ∀ T R : RankedHistory n, RankMove T R → weight T R = ρ
  /-- NNI moves have weight `1`. -/
  weight_nni : ∀ T R : RankedHistory n, NNIMove T R → weight T R = 1
  /-- The distance is the infimum of total weights of joining walks. -/
  dist_eq : ∀ T R : RankedHistory n,
    dist T R = sInf {c : ℝ | ∃ p : graph.Walk T R, walkWeight graph weight p = c}
  /-- At `ρ = 1` the graph is connected. -/
  connected_of_rho_one : ρ = 1 → graph.Connected

/-- **RNNI graph of ranked phylogenetic trees** (Collienne–Gavryushkin 2021, section
"Definitions and background results"). For `n ≥ 1` and a real `ρ ≥ 0`, `RNNI(ρ)` is the
graph data over the ranked trees on `n` leaves: vertices are the ranked labeled histories
`RankedHistory n` (leaves labelled by `Fin n`, internal-node ranks `1, …, n - 1`), two trees
are adjacent exactly for a rank move or an NNI move on consecutive ranks (defined via the
cluster representation `clustersOf`, where `clustersOf T i` is the leaf set merged at rank
`i.val + 1`), rank moves have weight `ρ`, NNI moves have weight `1`, and the RNNI distance
is the infimum of total walk weights over joining walks. A rank move transposes the
clusters at two consecutive ranks when they are disjoint; an NNI move rewires an edge
joining consecutively ranked nodes, keeping every other cluster and splitting the same
parent cluster into the same three blocks. At `ρ = 1` every specified weight is `1` and
the graph is connected. Trees have `n ≥ 1` leaves: `hn` excludes the degenerate `n = 0`
case.

Source: L. Collienne and A. Gavryushkin, "Computing nearest neighbour interchange
distances between ranked phylogenetic trees", Journal of Mathematical Biology 82 (2021),
article 8, https://doi.org/10.1007/s00285-021-01567-5 (PMC7835203; section "Definitions
and background results"). -/
public def_wanted rnniGraph (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hn : 1 ≤ n) : RNNIGraphData n ρ

end WantedExt.Biology.RNNIGraphWanted
