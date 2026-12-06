/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-! # Edge counts on the weight levels of the cumomer cascade -/

@[expose] public section

namespace WantedExt.Biology.CumomerCascadeEdgeCountsWanted

/-- The weight-conserving edges on weight level `k` of a unimolecular reaction transporting every
position in `pool` by the injective atom map `f`: the pairs `(S, f(S))` for the `k`-element
sets `S` of positions in `pool`. A cumomer is its finite set of labeled positions; positions
outside that set are wildcards, and its weight is the set's cardinality. -/
def unimolecularEdges {α β : Type*} [DecidableEq α] [DecidableEq β]
    (pool : Finset α) (f : α ↪ β) (k : ℕ) : Finset (Finset α × Finset β) :=
  (pool.powersetCard k).image fun labels => (labels, labels.map f)

/-- The weight-conserving assembly edges on weight level `k` from two substrate roles to their
product. The atom maps identify each substrate's positions in the product. A label set
entirely in one fragment gives a same-level edge; the other substrate is all wildcard. The sum
tags keep substrate roles distinct even when the two pools are the same chemical species. -/
def assemblyEdges {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ) (k : ℕ) :
    Finset ((Finset α ⊕ Finset β) × Finset γ) :=
  ((A.powersetCard k).image fun labels => (Sum.inl labels, labels.map a)) ∪
    ((B.powersetCard k).image fun labels => (Sum.inr labels, labels.map b))

/-- The weight-conserving splitting edges on weight level `k`. Reversing the assembly edges
retains exactly the splits whose labeled positions all lie in one fragment. Splits that
decrease weight lead to the sink under the cumomer translation and are absent from this level. -/
def splittingEdges {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ) (k : ℕ) :
    Finset (Finset γ × (Finset α ⊕ Finset β)) :=
  (assemblyEdges A B a b k).image Prod.swap

/-- Substrate cumomer pairs feeding `labels` through assembly. An empty label set denotes
an all-wildcard substrate; a nonempty set denotes a node at its cardinality's weight level. -/
def assemblyInputs {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ) (labels : Finset γ) :
    Finset (Finset α × Finset β) :=
  (A.powerset.product B.powerset).filter fun inputs =>
    inputs.1.map a ∪ inputs.2.map b = labels

/-- On each positive weight level `k` of the cumomer cascade, a unimolecular reaction of
width `s` has `s.choose k` edges, and assembly or splitting with widths `q` and `r` has
`q.choose k + r.choose k` edges. For a reversible reaction these are the separate forward
and backward counts. A pool of `s` positions has `s.choose k` cumomer nodes.

Here widths are finite position-set cardinalities, atom maps are injective, and their
product images are disjoint. The product pool consists of their union, so its width is
`A.card + B.card`. Its node count bounds the same-level incoming edge count, equivalently
`A.card.choose k + B.card.choose k ≤ (A.card + B.card).choose k`. Every remaining product
node has assembly inputs, and every such input pair consists of two positive-weight
cumomers with weights strictly below `k` and summing to `k`. Weight zero is excluded, as
in the translation that removes all-wildcard nodes; no upper bound on `k` is required.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 1, 2 and 4, Lemma 2 and the appendix proof of Lemma 1. -/
theorem_wanted edge_counts_on_weight_levels {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ)
    (hdisjoint : Disjoint (A.map a) (B.map b)) (k : ℕ) (hk : 0 < k) :
    let C := A.map a ∪ B.map b
    let E := assemblyEdges A B a b k
    (unimolecularEdges A a k).card = A.card.choose k ∧
    E.card = A.card.choose k + B.card.choose k ∧
    (splittingEdges A B a b k).card = A.card.choose k + B.card.choose k ∧
    (∀ pool : Finset γ, (pool.powersetCard k).card = pool.card.choose k) ∧
    (C.powersetCard k).card = (A.card + B.card).choose k ∧
    A.card.choose k + B.card.choose k ≤ (A.card + B.card).choose k ∧
    E.card ≤ (C.powersetCard k).card ∧
    (∀ labels ∈ C.powersetCard k \ E.image Prod.snd,
      (assemblyInputs A B a b labels).Nonempty ∧
      ∀ inputs ∈ assemblyInputs A B a b labels,
        0 < inputs.1.card ∧ inputs.1.card < k ∧
        0 < inputs.2.card ∧ inputs.2.card < k ∧
        inputs.1.card + inputs.2.card = k)

end WantedExt.Biology.CumomerCascadeEdgeCountsWanted
