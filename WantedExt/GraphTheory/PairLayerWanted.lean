/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.PairLayer

@[expose] public section

namespace MathlibExt.GraphTheory.PairLayerWanted

open SimpleGraph

universe u v

/-- The pair-layer graph of initial order `m` and depth `d` has disjoint layers `0, …, d`.
Layer zero is the finite base-label type `α`; each successor layer consists of its predecessor's
unordered two-element subsets. Adjacency is exactly the parent–child relation in either direction,
the layer sizes satisfy the binomial recurrence, and the graph is simple and bipartite by parity.
Every bijection of base labels extends to the corresponding relabelling graph isomorphism.
Finiteness is used to express the initial order and layer sizes; no nonemptiness is required.

Source: the pair-layer constructors, parents and adjacency in
[`CompactnessAndDegeneracy.lean`, lines 11979–12153][source].

[source]: https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/CompactnessAndDegeneracy.lean#L11979-L12153 -/
public theorem_wanted pairLayerGraph_spec (α : Type u) [Fintype α] (m d : ℕ)
    (hm : Fintype.card α = m) :
    (PairLayer α 0 = α ∧ Fintype.card (PairLayer α 0) = m) ∧
    (∀ i : ℕ, i < d →
      PairLayer α (i + 1) = {s : Finset (PairLayer α i) // s.card = 2}) ∧
    (∀ i j : Fin (d + 1), i ≠ j →
      Disjoint {x : PairLayerVertex α d | x.1 = i} {x | x.1 = j}) ∧
    (∀ i : ℕ, i < d → ∀ y : PairLayer α (i + 1), y.parents.card = 2) ∧
    (∀ a b : PairLayerVertex α d,
      (pairLayerGraph α d).Adj a b ↔
        ∃ (i : ℕ) (hi : i < d) (x : PairLayer α i) (y : PairLayer α (i + 1)),
          x ∈ y.parents ∧
            (a = ⟨⟨i, by omega⟩, x⟩ ∧ b = ⟨⟨i + 1, by omega⟩, y⟩ ∨
              a = ⟨⟨i + 1, by omega⟩, y⟩ ∧ b = ⟨⟨i, by omega⟩, x⟩)) ∧
    (∀ i : ℕ, i < d →
      Fintype.card (PairLayer α (i + 1)) = (Fintype.card (PairLayer α i)).choose 2) ∧
    (pairLayerGraph α d).IsBipartiteWith {x | Even (x.1 : ℕ)} {x | Odd (x.1 : ℕ)} ∧
    (∀ (β : Type v) (e : α ≃ β),
      ∃ f : pairLayerGraph α d ≃g pairLayerGraph β d,
        ∀ x : PairLayerVertex α d, f x = ⟨x.1, PairLayer.relabel e x.1 x.2⟩)

end MathlibExt.GraphTheory.PairLayerWanted
