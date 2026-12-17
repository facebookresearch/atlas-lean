/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchingRamsey
import MathlibExt.Combinatorics.Graph.MycielskiTheorem
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph

-- The pattern is itself a perfect matching, including the empty pattern.
example (k : ℕ) : (⊤ : (matchingGraph k).Subgraph).IsPerfectMatching := by
  refine ⟨?_, fun _ => trivial⟩
  rintro ⟨i, b⟩ _
  refine ⟨(i, !b), ?_, ?_⟩
  · change (matchingGraph k).Adj (i, b) (i, !b)
    cases b <;> simp [matchingGraph]
  · rintro ⟨j, c⟩ h
    change (matchingGraph k).Adj (i, b) (j, c) at h
    obtain ⟨hbc, rfl⟩ : b ≠ c ∧ i = j := by simpa [matchingGraph] using h
    cases b <;> cases c <;> simp_all

-- At the one-edge boundary both vertices are needed. With two edges per side, five suffice.
example : graphPairRamsey (matchingGraph 1) (matchingGraph 1) = 2 :=
  graphPairRamsey_matchingGraph 1 1 (by decide) (by decide)

example : graphPairRamsey (matchingGraph 2) (matchingGraph 2) = 5 :=
  graphPairRamsey_matchingGraph 2 2 (by decide) (by decide)

-- At four vertices the star and its complement (a triangle and an isolated vertex) both
-- miss a two-edge matching. Check this directly on injective vertex maps.
example : let R := starGraph (0 : Fin 4)
    ¬matchingGraph 2 ⊑ R ∧ ¬matchingGraph 2 ⊑ Rᶜ := by
  let R := starGraph (0 : Fin 4)
  have check (G : SimpleGraph (Fin 4)) (ht : ∀ f : Fin 2 × Bool → Fin 4, Function.Injective f →
      ¬∀ i, G.Adj (f (i, false)) (f (i, true))) : ¬matchingGraph 2 ⊑ G := by
    rintro ⟨f⟩
    exact ht f f.injective fun i => f.toHom.map_adj (by simp [matchingGraph])
  exact ⟨check R (by decide +kernel), check Rᶜ (by decide +kernel)⟩

-- The colors need not be ordered by their target sizes.
example : graphPairRamsey (matchingGraph 2) (matchingGraph 4) = 9 := by
  rw [graphPairRamsey_symm, graphPairRamsey_matchingGraph 4 2 (by decide) (by decide)]

-- Chromatic forcing is not just a corollary for hosts containing a large clique. There is
-- even a triangle-free finite host forcing a red three-matching or a blue two-matching.
example : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.CliqueFree 3 ∧
    ∀ C : G.EdgeLabeling Bool,
      matchingGraph 3 ⊑ C.labelGraph false ∨ matchingGraph 2 ⊑ C.labelGraph true := by
  obtain ⟨V, hV, G, hfree, hχ⟩ := MetaMathlibExt.mycielski_theorem.{0,0,0}.2 7
  exact ⟨V, hV, G, hfree, fun C =>
    matchingGraph_of_le_chromaticNumber G 3 2 (by decide) (by decide) hχ C⟩
