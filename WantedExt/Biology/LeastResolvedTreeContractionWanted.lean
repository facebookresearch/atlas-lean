/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.AhoTreeCharacterization

/-! # Edge contraction preserves least resolved trees of best match graphs -/

@[expose] public section

namespace WantedExt.Biology.LeastResolvedTreeContractionWanted

open Cslib.Bioinformatics.Phylogenetics.Splits WantedExt.Biology.AhoTreeCharacterizationWanted

/-- **Edge contraction preserves least resolved trees of best match graphs.** A rooted
phylogenetic tree on the finite leaf set `α` is encoded by its hierarchy `H` of clusters
(`IsHierarchy Finset.univ H`), and its best match graph for the leaf colouring `σ` is
`bestMatchGraph H σ`. An inner edge corresponds to the cluster of its lower endpoint, a
cluster of `H` with more than one leaf that is not the root cluster `Finset.univ`, and
contracting a set of inner edges deletes their clusters from `H`. The tree is least resolved
when contracting any nonempty set of inner edges changes its best match graph.

Let `H` be least resolved and let `𝒜 ⊆ H` be a set of inner clusters. Then:
the contracted tree `H \ 𝒜` is again least resolved; if `𝒜` is nonempty, the contraction
strictly enlarges the best match graph, `bestMatchGraph H σ < bestMatchGraph (H \ 𝒜) σ` in the
subgraph order of digraphs; and contracting two distinct inner edges one at a time gives two
distinct best match graphs. The colour set is nonempty, the source's standing condition.

Source: D. Schaller, M. Geiß, M. Hellmuth, P. F. Stadler, "Arc-completion of 2-colored
best match graphs to binary-explainable best match graphs", arXiv:2103.06665 (2021),
Definitions 1 and 3, Propositions 1 and 2, Theorem 1, Corollaries 1 and 2,
https://doi.org/10.48550/arXiv.2103.06665. -/
public theorem_wanted contraction_preserves_leastResolved
    {α S : Type*} [Fintype α] [DecidableEq α] [Nonempty S]
    (H : Finset (Finset α)) (hH : IsHierarchy Finset.univ H) (σ : α → S)
    (hLRT : ∀ ℬ : Finset (Finset α), ℬ.Nonempty → ℬ ⊆ H →
      (∀ C ∈ ℬ, 1 < C.card ∧ C ≠ Finset.univ) →
        bestMatchGraph (H \ ℬ) σ ≠ bestMatchGraph H σ)
    (𝒜 : Finset (Finset α)) (h𝒜 : 𝒜 ⊆ H)
    (hinner : ∀ C ∈ 𝒜, 1 < C.card ∧ C ≠ Finset.univ) :
    (∀ ℬ : Finset (Finset α), ℬ.Nonempty → ℬ ⊆ H \ 𝒜 →
      (∀ C ∈ ℬ, 1 < C.card ∧ C ≠ Finset.univ) →
        bestMatchGraph ((H \ 𝒜) \ ℬ) σ ≠ bestMatchGraph (H \ 𝒜) σ) ∧
      (𝒜.Nonempty → bestMatchGraph H σ < bestMatchGraph (H \ 𝒜) σ) ∧
      (∀ C ∈ H, ∀ C' ∈ H, 1 < C.card → C ≠ Finset.univ → 1 < C'.card → C' ≠ Finset.univ →
        C ≠ C' → bestMatchGraph (H.erase C) σ ≠ bestMatchGraph (H.erase C') σ)

end WantedExt.Biology.LeastResolvedTreeContractionWanted
