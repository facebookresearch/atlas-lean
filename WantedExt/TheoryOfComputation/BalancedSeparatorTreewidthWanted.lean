/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Balanced separators of size `k + 1` in graphs of treewidth at most `k`
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Filter
public import MathlibExt.Combinatorics.SimpleGraph.TreeDecomposition

@[expose] public section

namespace Cslib.BalancedSeparatorTreewidthWanted

open Classical in
/-- **Balanced separator of size `k + 1`.** Let `G` be a finite graph of treewidth at most `k`
(that is, `G` has a tree decomposition whose bags all have at most `k + 1` vertices). Then for
every finite set `W` of vertices of `G` there is a set `S` of at most `k + 1` vertices of `G`
such that every connected component of `G - S` contains at most half of the vertices of `W`
(at most `W.card / 2`). Above, a vertex `w` counts toward the component of `u` in `G - S`
exactly when `u` and `w` are joined by a walk of `G` whose support avoids `S`; ranging `u`
over all vertices outside `S` covers every connected component of `G - S`. Finiteness of `G`
is supplied as `[Fintype V]`, matching the finite graphs of the sources.

Sources: Hans L. Bodlaender, Pål Grønås Drange, Markus S. Dregi, Fedor V. Fomin, Daniel
Lokshtanov and Michał Pilipczuk, "A `c^k n` 5-Approximation Algorithm for Treewidth", *SIAM
Journal on Computing* 45(2) (2016), arXiv:1304.6321; Tuukka Korhonen, "A Single-Exponential
Time 2-Approximation Algorithm for Treewidth", *FOCS* (2021), arXiv:2104.07463. -/
public theorem_wanted balanced_separator_of_hasTreewidthAtMost {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hG : G.HasTreewidthAtMost k) (W : Finset V) :
    ∃ S : Finset V, S.card ≤ k + 1 ∧ ∀ u : V, u ∉ S →
      (Finset.univ.filter fun w => w ∈ W ∧ ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∉ S).card
        ≤ W.card / 2

end Cslib.BalancedSeparatorTreewidthWanted
