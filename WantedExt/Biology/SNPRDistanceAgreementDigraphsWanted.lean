/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SNPRDistanceAgreementDigraphs

/-!
# Bounds on weighted tree-child SNPR distance

The agreement minimum uses the published root convention, with no uniqueness condition on
sources of out-degree two. The lower bound is stated without division by clearing the positive
denominator two: no rounding of a natural-number half is involved.
-/

@[expose] public section

namespace Phylogenetics.SNPR

/-- **SNPR distance bounds via agreement digraphs.**
`g` is a rooted binary tree-child network on the nonempty finite set of `n` taxa.
`h` is a rooted binary tree-child network on those same taxa.
Half the minimum sum of cut sizes of an agreement tree-child digraph is at most their weighted
tree-child SNPR distance, and the distance is at most that minimum. Every intermediate network
is tree-child. Reticulation insertion and deletion have weight one; prune-and-regraft has weight
two. The first inequality is multiplied by two, not rounded.

Sources: S. Kelk, S. Linz and C. Semple, *Bounding the SNPR Distance Between Two Tree-Child
Networks Using Generalised Agreement Forests*, Electron. J. Combin. 32(3) (2025), P3.46,
Theorem 1 (Lemmas 13 and 14), https://doi.org/10.37236/13976. -/
public theorem_wanted snprDistanceBoundsViaAgreementDigraphs (n : ℕ) (g h : Arcs)
    (hg : isNetwork n g = true) (hh : isNetwork n h = true) :
    agreementMinimum n g h ≤ 2 * distance n g h ∧ distance n g h ≤ agreementMinimum n g h

end Phylogenetics.SNPR
