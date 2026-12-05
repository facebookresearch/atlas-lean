/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ValidPlaneTrees

/-!
# Greedy valid plane tree and connectivity of the local-move graph

This module collects the results of Section 3 of Black, Drellich and Tymoczko on the graph
`𝒢_P` of valid local moves between the `P`-valid plane trees `𝒱(P)` of a word `P` of length
`2n` over a complementary alphabet, with edge sets of plane trees, local moves, the greedy
algorithm and the total distance `d_T` as in
`Domains.Biology.ComputationalBiology.ValidPlaneTrees`.

## Main results

* `greedy_validPlaneTree_and_localMoveGraph_connected`: for a complementary alphabet `A`, a
  word `P` and a number of edges `n`, the graph `𝒢_P` is preconnected; and if `𝒱(P)` is
  nonempty, the greedy algorithm ends with an empty stack and its pairs form a tree
  `T₀ ∈ 𝒱(P)`, the directed graph `𝒢_P⁺` of valid type 2 moves has no directed cycle, every
  `T ∈ 𝒱(P)` other than `T₀` admits a valid type 2 move while `T₀` admits none, type 2 moves
  lead from every `T ∈ 𝒱(P)` to `T₀`, and a tree of `𝒱(P)` is a sink of `𝒢_P⁺`, respectively
  has the least total distance in `𝒱(P)`, exactly when it is `T₀`.

## References

* F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA
  secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Theorems 3.4,
  3.6 and 3.7, Corollaries 3.5, 3.8, 3.10 and 3.11; numbering from that version.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ValidPlaneTrees

variable {α : Type*} [DecidableEq α]

/-- **Greedy valid plane tree and connectivity of the local-move graph.** Let `A` be a
complementary alphabet on a type `α` with decidable equality, let `P : ℕ → α` be a word
with letters `p_k = P k`, read on `p₁ ⋯ p_{2n}`, and let `𝒱(P) = validTrees A P n` be its
set of `P`-valid plane trees with `n` edges. Then:

1. any two trees of `𝒱(P)` are joined by a path in the graph `𝒢_P = localMoveGraph A P n` of
   valid local moves.

If moreover `𝒱(P)` is nonempty, then, writing `T₀ = greedyTree A P n` and `T → T'` for a
valid type 2 move `ValidType2Move A P n T T'`:

2. the greedy algorithm ends with an empty stack, `(greedyRun A P (2 * n)).1 = []`, and its
   pairs form a `P`-valid plane tree, `T₀ ∈ 𝒱(P)`;
3. the directed graph `𝒢_P⁺` of these arrows has no directed cycle;
4. every `T ∈ 𝒱(P)` with `T ≠ T₀` has an arrow `T → T'`, and `T₀` has none;
5. a finite chain of arrows leads from every `T ∈ 𝒱(P)` to `T₀`;
6. for `T ∈ 𝒱(P)`: `T` has no arrow `T → T'` if and only if `T = T₀`, and
   `totalDistance T ≤ totalDistance T'` for all `T' ∈ 𝒱(P)` if and only if `T = T₀`.

Source: F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for
RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017),
Theorems 3.4, 3.6 and 3.7, Corollaries 3.5, 3.8, 3.10 and 3.11. -/
theorem greedy_validPlaneTree_and_localMoveGraph_connected (A : ComplementaryAlphabet α)
    (P : ℕ → α) (n : ℕ) :
    (localMoveGraph A P n).Preconnected ∧
      ((validTrees A P n).Nonempty →
        ((greedyRun A P (2 * n)).1 = [] ∧ greedyTree A P n ∈ validTrees A P n) ∧
        (∀ S, ¬ Relation.TransGen (ValidType2Move A P n) S S) ∧
        ((∀ T ∈ validTrees A P n, T ≠ greedyTree A P n → ∃ T', ValidType2Move A P n T T') ∧
          ∀ T', ¬ ValidType2Move A P n (greedyTree A P n) T') ∧
        (∀ T ∈ validTrees A P n,
          Relation.ReflTransGen (ValidType2Move A P n) T (greedyTree A P n)) ∧
        ∀ T ∈ validTrees A P n,
          ((∀ T', ¬ ValidType2Move A P n T T') ↔ T = greedyTree A P n) ∧
          ((∀ T' ∈ validTrees A P n, totalDistance T ≤ totalDistance T') ↔
            T = greedyTree A P n)) :=
  ⟨localMoveGraph_preconnected, fun hne =>
    ⟨⟨greedyRun_fst_eq_nil hne, greedyTree_mem_validTrees hne⟩, not_transGen_validType2Move,
      ⟨fun _ hT hg => exists_validType2Move_of_ne_greedyTree hT hg,
        greedyTree_not_validType2Move hne⟩,
      fun _ hT => reflTransGen_validType2Move_greedyTree hT,
      fun _ hT => ⟨forall_not_validType2Move_iff hT, forall_totalDistance_le_iff hT⟩⟩⟩

end Domains.Biology.ComputationalBiology.ValidPlaneTrees
