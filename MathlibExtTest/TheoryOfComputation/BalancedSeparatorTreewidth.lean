/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.BalancedSeparatorTreewidth

/-!
# Tests for balanced separators and tree-width

Apply the balanced-separator theorem to the path on seven vertices with proper marked subsets
of four and five vertices, checking the half-cardinality bound for even and odd sizes.

## References

* Hans L. Bodlaender, Pål Grønås Drange, Markus S. Dregi, Fedor V. Fomin, Daniel Lokshtanov
  and Michał Pilipczuk, "A c^k n 5-Approximation Algorithm for Treewidth",
  SIAM Journal on Computing 45(2) (2016), arXiv:1304.6321.
* Tuukka Korhonen, "A Single-Exponential Time 2-Approximation Algorithm for Treewidth",
  FOCS (2021), arXiv:2104.07463.
-/

namespace MathlibExtTest.TheoryOfComputation.BalancedSeparatorTreewidth

open Classical in
example : ∃ S : Finset (Fin 7), S.card ≤ 2 ∧ ∀ u : Fin 7, u ∉ S →
    (Finset.univ.filter fun w => w ∈ ({0, 2, 4, 6} : Finset (Fin 7)) ∧
      ∃ p : (SimpleGraph.pathGraph 7).Walk u w, ∀ x ∈ p.support, x ∉ S).card ≤ 2 := by
  simpa using
    Cslib.BalancedSeparatorTreewidthWanted.balanced_separator_of_hasTreewidthAtMost
      (SimpleGraph.pathGraph 7) 1 (SimpleGraph.isTree_pathGraph_add_one 6).hasTreewidthAtMost_one
      {0, 2, 4, 6}

open Classical in
example : ∃ S : Finset (Fin 7), S.card ≤ 2 ∧ ∀ u : Fin 7, u ∉ S →
    (Finset.univ.filter fun w => w ∈ ({0, 1, 3, 5, 6} : Finset (Fin 7)) ∧
      ∃ p : (SimpleGraph.pathGraph 7).Walk u w, ∀ x ∈ p.support, x ∉ S).card ≤ 2 := by
  simpa using
    Cslib.BalancedSeparatorTreewidthWanted.balanced_separator_of_hasTreewidthAtMost
      (SimpleGraph.pathGraph 7) 1 (SimpleGraph.isTree_pathGraph_add_one 6).hasTreewidthAtMost_one
      {0, 1, 3, 5, 6}

end MathlibExtTest.TheoryOfComputation.BalancedSeparatorTreewidth
