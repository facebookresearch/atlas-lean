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

/-- **RNNI graph of ranked phylogenetic trees** (Collienne–Gavryushkin 2021, section
"Definitions and background results"). The vertices are the ranked labeled histories
`RankedHistory n` (leaves labelled by `Fin n`, internal-node ranks `1, …, n - 1`), and two
distinct trees are adjacent when one is obtained from the other by a rank move or an NNI move
on consecutive ranks (defined via the cluster representation `clustersOf`, where
`clustersOf T i` is the leaf set merged at rank `i.val + 1`). A rank move transposes the
clusters at two consecutive ranks when they are disjoint; an NNI move rewires an edge joining
consecutively ranked nodes, keeping every other cluster and splitting the same parent cluster
into the same three blocks. `SimpleGraph.fromRel` makes the move relation symmetric and drops
loops.

Source: L. Collienne and A. Gavryushkin, "Computing nearest neighbour interchange
distances between ranked phylogenetic trees", Journal of Mathematical Biology 82 (2021),
article 8, https://doi.org/10.1007/s00285-021-01567-5 (PMC7835203; section "Definitions
and background results"). -/
def rnniGraph (n : ℕ) : SimpleGraph (RankedHistory n) :=
  SimpleGraph.fromRel fun T R => RankMove T R ∨ NNIMove T R

open Classical in
/-- **RNNI edge weights.** The weight of the ordered pair `(T, R)` is `ρ` when `R` is obtained
from `T` by a rank move and `1` otherwise, so NNI moves have weight `1`; a pair that is both a
rank move and an NNI move has weight `ρ`, and pairs that are not edges, which no walk uses,
have weight `1`. -/
noncomputable def rnniWeight {n : ℕ} (ρ : ℝ) (T R : RankedHistory n) : ℝ :=
  if RankMove T R then ρ else 1

/-- **RNNI distance.** The infimum of the total weights `walkWeight` of the walks joining `T`
and `R` in `rnniGraph n`, with edges weighted by `rnniWeight ρ`. As `sInf` of the empty set
of reals is `0`, a disconnected pair has distance `0`. The values are meaningful only for
`ρ ≥ 0`: for `ρ < 0` the set of walk weights can be unbounded below, and `sInf` of such a
set is also the junk value `0`. -/
noncomputable def rnniDist {n : ℕ} (ρ : ℝ) (T R : RankedHistory n) : ℝ :=
  sInf {c : ℝ | ∃ p : (rnniGraph n).Walk T R, walkWeight (rnniGraph n) (rnniWeight ρ) p = c}

/-- **RNNI graph is connected.** For `n ≥ 1`, any two ranked trees on `n` leaves are joined by
a walk in `rnniGraph n`, that is, by a sequence of rank moves and NNI moves.

Source: L. Collienne and A. Gavryushkin, "Computing nearest neighbour interchange
distances between ranked phylogenetic trees", Journal of Mathematical Biology 82 (2021),
article 8, https://doi.org/10.1007/s00285-021-01567-5 (PMC7835203; section "Definitions
and background results"; constructively Proposition 1, the algorithm FindPath). -/
public theorem_wanted rnniGraph_connected {n : ℕ} (hn : 1 ≤ n) : (rnniGraph n).Connected

end WantedExt.Biology.RNNIGraphWanted
