/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.ForestLeafSubsets

/-! Unrestricted one-degeneracy applies to paths and to disconnected edgeless graphs. -/

namespace SimpleGraph.TestsForestLeafSubsets

example (n : ℕ) : (SimpleGraph.pathGraph n).IsDegenerate 1 :=
  (SimpleGraph.isAcyclic_iff_isDegenerate_one _).mp (SimpleGraph.isAcyclic_pathGraph n)
example : (⊥ : SimpleGraph (Fin 4)).LeafSubsets Finset.univ := by
  intro A _ h; obtain ⟨x,hx⟩ := h; exact ⟨x,hx,fun _ _ _ _ h => h.elim⟩

end SimpleGraph.TestsForestLeafSubsets
