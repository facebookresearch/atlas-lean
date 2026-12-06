/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.SignedStructuralBalance

namespace WantedExt.GraphTheory.StructuralBalance

/-- **Structural balance of complete signed graphs.** For `n ≥ 1`, a signing of `K_n` has
an even number of negative edges in every triangle if and only if its vertices split into
at most two groups, with positive edges within groups and negative edges between groups.
The label `false` means positive and `true` means negative; the groups are the Boolean fibers
of `side`, and either may be empty. This includes `n = 1` and `n = 2`, when there are no triangles.
For the forward direction, any pivot and its positive neighbors form one group, and its negative
neighbors form the other.

Source: D. Easley and J. Kleinberg, *Networks, Crowds, and Markets*, Cambridge University Press,
2010, §5.2, Balance Theorem:
https://www.cs.cornell.edu/home/kleinber/networks-book/networks-book.pdf -/
public theorem_wanted structuralBalance (n : ℕ) (hn : 1 ≤ n)
    (σ : SimpleGraph.TopEdgeLabeling (Fin n) Bool) :
    σ.IsTriangleBalanced ↔ ∃ side : Fin n → Bool, σ.IsInducedBy side

end WantedExt.GraphTheory.StructuralBalance
