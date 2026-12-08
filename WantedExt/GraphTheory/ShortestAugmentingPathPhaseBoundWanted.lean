/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matching.ShortAugmentingPath
public import MathlibExt.Combinatorics.HopcroftKarpAugmentingPathsLengthAddCardInterLe
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring

namespace MathlibExt.Combinatorics.Matching

open MetaMathlibExt
open scoped symmDiff

/-- An augmenting walk of minimum edge length among all augmenting walks for `M`. -/
@[expose] public def IsShortestAugmentingWalk {V : Type*} {G : SimpleGraph V}
    (M : Finset (Sym2 V)) {u v : V} (p : G.Walk u v) : Prop :=
  IsAugmentingWalk M p ∧
    ∀ (a b : V) (q : G.Walk a b), IsAugmentingWalk M q → p.length ≤ q.length

/-- Simultaneous augmentation along an inclusion-maximal family of vertex-disjoint shortest
augmenting walks. The empty family is admissible exactly when there is no shortest augmenting walk;
in that case the matching is unchanged, extending a terminated run without adding augmentation
phases. -/
@[expose] public def IsShortestAugmentingPhase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (M M' : Finset (Sym2 V)) : Prop :=
  ∃ (k : ℕ) (paths : Fin k → (u : V) × (v : V) × G.Walk u v),
    (∀ i, IsShortestAugmentingWalk M (paths i).2.2) ∧
    (∀ i j, i ≠ j → List.Disjoint (paths i).2.2.support (paths j).2.2.support) ∧
    (∀ (u v : V) (p : G.Walk u v), IsShortestAugmentingWalk M p →
      ∃ i, ¬ List.Disjoint p.support (paths i).2.2.support) ∧
    M' = M ∆ (Finset.univ.biUnion fun i => (paths i).2.2.edges.toFinset)

/-- **Hopcroft–Karp phase bound in finite general graphs.** A run starting with the empty
matching and taking inclusion-maximal families of vertex-disjoint shortest augmenting paths
strictly increases shortest augmenting length after each active phase. With `s = N.card` the
matching number and `n = Fintype.card V`, it reaches a maximum matching within
`⌈√s⌉ + ⌊√s⌋` augmentation phases, bounded by `2√s + 1 ≤ √(2n) + 1`. In bipartite graphs it
reaches a maximum matching within `2√n` phases. Length counts edges. Runs are extended by
stationary steps after termination; strict increase compares only existing augmenting paths.
In particular, graphs of matching number zero require zero augmentation phases.

Sources: J. E. Hopcroft and R. M. Karp, *An n^{5/2} algorithm for maximum matchings in bipartite
 graphs*, SIAM Journal on Computing 2 (1973), §2; N. Blum, *Maximum Matching in General Graphs
Without Explicit Consideration of Blossoms Revisited*, https://arxiv.org/abs/1509.04927, §3;
U. Zwick, *Lecture notes on: Maximum matching in bipartite and non-bipartite graphs*, §5;
S. Micali and V. V. Vazirani, *An O(sqrt(|V|) |E|) algorithm for finding maximum matching in
 general graphs*, FOCS (1980).
-/
public theorem_wanted shortest_augmenting_path_phase_bound {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (N : Finset (Sym2 V))
    (hNG : ∀ e ∈ N, e ∈ G.edgeSet)
    (hN : ∀ e₁ ∈ N, ∀ e₂ ∈ N, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hmax : ∀ N' : Finset (Sym2 V), (∀ e ∈ N', e ∈ G.edgeSet) →
      (∀ e₁ ∈ N', ∀ e₂ ∈ N', e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂) → N'.card ≤ N.card)
    (M : ℕ → Finset (Sym2 V))
    (hMG : ∀ i, ∀ e ∈ M i, e ∈ G.edgeSet)
    (hM : ∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)
    (hstart : M 0 = ∅)
    (hphase : ∀ i, IsShortestAugmentingPhase G (M i) (M (i + 1))) :
    (∀ (i : ℕ) (u v a b : V) (p : G.Walk u v) (q : G.Walk a b),
      IsShortestAugmentingWalk (M i) p → IsAugmentingWalk (M (i + 1)) q →
        p.length < q.length) ∧
    (∃ t : ℕ, t ≤ Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t) ∧
    ((Nat.ceil (Real.sqrt (N.card : ℝ)) + Nat.floor (Real.sqrt (N.card : ℝ)) : ℕ) : ℝ) ≤
      2 * Real.sqrt (N.card : ℝ) + 1 ∧
    2 * Real.sqrt (N.card : ℝ) + 1 ≤ Real.sqrt (2 * (Fintype.card V : ℝ)) + 1 ∧
    (G.IsBipartite → ∃ t : ℕ, (t : ℝ) ≤ 2 * Real.sqrt (Fintype.card V : ℝ) ∧
      (M t).card = N.card ∧ ∀ i, t ≤ i → M i = M t)

end MathlibExt.Combinatorics.Matching
