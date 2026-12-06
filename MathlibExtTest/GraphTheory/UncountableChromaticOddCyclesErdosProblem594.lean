/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.UncountableChromaticOddCyclesErdosProblem594

/-!
# Tests for Erdős Problem 594

The complete graph on sets of natural numbers has no countable coloring, by Cantor's theorem.
We apply the exported theorem to this graph and derive arbitrarily long odd cycles in any
graph with no proper coloring by natural numbers.
-/

namespace MathlibExtTest.GraphTheory.UncountableChromaticOddCyclesErdosProblem594

open MathlibExt.GraphTheory.UncountableChromaticOddCyclesErdosProblem594Wanted

example : ∃ N : ℕ, ∀ k ≥ N, ∃ (v : Set ℕ) (w : (⊤ : SimpleGraph (Set ℕ)).Walk v v),
    w.IsCycle ∧ w.length = 2 * k + 1 := by
  have hG : IsEmpty ((⊤ : SimpleGraph (Set ℕ)).Coloring ℕ) :=
    ⟨fun C ↦ Function.cantor_injective C (SimpleGraph.Hom.injective_of_top_hom C)⟩
  exact uncountableChromaticOddCycles_holds (Set ℕ) ⊤ hG

example (V : Type) (G : SimpleGraph V) (hG : IsEmpty (G.Coloring ℕ)) (M : ℕ) :
    ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ ∃ k : ℕ, w.length = 2 * k + 1 ∧ M < w.length := by
  obtain ⟨N, hN⟩ := uncountableChromaticOddCycles_holds V G hG
  obtain ⟨v, w, hw, hlen⟩ := hN (max N M) (le_max_left N M)
  refine ⟨v, w, hw, max N M, hlen, ?_⟩
  have hM : M ≤ max N M := le_max_right N M
  omega

end MathlibExtTest.GraphTheory.UncountableChromaticOddCyclesErdosProblem594
