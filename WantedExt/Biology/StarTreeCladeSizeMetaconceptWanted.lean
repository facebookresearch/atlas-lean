/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CladeSizeMetaconcept

/-! # The star tree minimizes 2-positive clade size metaconcepts -/

@[expose] public section

namespace WantedExt.Biology.StarTreeCladeSizeMetaconceptWanted

open WantedExt.Biology.CladeSizeMetaconceptWanted

/-- For every `n ≥ 1` and every 2-positive `f : RealGeTwo → ℝ` (not necessarily
increasing), the star tree is the unique minimizer of the clade size metaconcept
`Φ^N_f` on the tree shapes `TreeShape n` with `n` leaves. The star is the
one-vertex tree for `n = 1`, and for `n ≥ 2` the tree whose root is the only
internal vertex. The minimum value is `f n` for `n ≥ 2` and `0` for `n = 1`.

Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
Bulletin of Mathematical Biology 87(9) (2025), 134, Proposition 3.22 (p. 36) and
Lemma 3.28 (p. 39), https://doi.org/10.1007/s11538-025-01509-y (preprint
arXiv:2506.08614). -/
public theorem_wanted starTree_minimizes_cladeSizeMetaconcept (n : ℕ) (hn : 1 ≤ n)
    (f : RealGeTwo → ℝ) (hf : TwoPositive f) :
    ∃ S : RootedTree n,
      (2 ≤ n → internalVertices S = {S.root}) ∧
      (n = 1 → S.vertexCount = 1) ∧
      (∀ h2 : 2 ≤ n, (cladeSizeMetaconcept n hn).statistic f (treeShape S) =
        f ⟨(n : ℝ), by exact_mod_cast h2⟩) ∧
      (n = 1 → (cladeSizeMetaconcept n hn).statistic f (treeShape S) = 0) ∧
      (∀ q : TreeShape n, (cladeSizeMetaconcept n hn).statistic f (treeShape S) ≤
        (cladeSizeMetaconcept n hn).statistic f q) ∧
      (∀ q : TreeShape n, (cladeSizeMetaconcept n hn).statistic f q =
        (cladeSizeMetaconcept n hn).statistic f (treeShape S) ↔ q = treeShape S)

end WantedExt.Biology.StarTreeCladeSizeMetaconceptWanted
