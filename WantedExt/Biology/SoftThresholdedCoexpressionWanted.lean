/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.WeightedTopologicalOverlap

/-! # Soft-thresholded coexpression adjacency and topological overlap -/

@[expose] public section

namespace WantedExt.Biology.SoftThresholdedCoexpressionWanted

open WeightedTopologicalOverlap

/-- For finitely many genes with nonconstant expression profiles on the same `n + 2` samples
and real soft-thresholding power `β ≥ 1`, the topological overlap of distinct genes lies in
`[0,1]`. It vanishes exactly when their unsigned adjacency is zero and they have no common
neighbor joined to both by positive weights. Nonconstant profiles and at least two samples
ensure that Pearson correlation is defined.

Here `adjacency x β` is zero on the diagonal and `|(x i).pearson (x j)| ^ β` off it;
`connectivity A i = ∑ u, A i u`; and, for distinct endpoints, `overlap A i j` is
`(∑ u ≠ i,j, A i u * A u j + A i j) / (min (connectivity A i) (connectivity A j) + 1 - A i j)`.
The zero diagonal makes the matrix-square sum in `overlap` equal to this endpoint-excluded sum.

Sources: K. L. Childs, R. M. Davidson and C. R. Buell, "Gene coexpression network analysis as
a source of functional annotation for rice genes", PLoS One (2011), Methods,
<https://doi.org/10.1371/journal.pone.0022196>; B. Zhang and S. Horvath, "A general framework for
weighted gene co-expression network analysis" (2005),
<https://doi.org/10.2202/1544-6115.1128>. -/
public theorem_wanted overlap_spec {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (x : V → Profile n) {β : ℝ} (hβ : 1 ≤ β) {i j : V} (hij : i ≠ j) :
    overlap (adjacency x β) i j ∈ Set.Icc 0 1 ∧
      (overlap (adjacency x β) i j = 0 ↔
        adjacency x β i j = 0 ∧
          ¬ ∃ u, 0 < adjacency x β i u ∧ 0 < adjacency x β u j)

end WantedExt.Biology.SoftThresholdedCoexpressionWanted
