/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ThresholdGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Linarith

open SimpleGraph

-- Induced versus ordinary subgraphs: the complete graph on four vertices has a spanning
-- copy of the four-vertex path and is nevertheless a threshold graph.
example : (pathGraph 4) ⊑ (⊤ : SimpleGraph (Fin 4)) ∧
    ¬(pathGraph 4) ⊴ (⊤ : SimpleGraph (Fin 4)) := by
  have ht : (⊤ : SimpleGraph (Fin 4)).IsThresholdGraph :=
    ⟨fun _ => 1, 0, fun _ _ h => iff_of_true h (by norm_num)⟩
  exact ⟨⟨⟨⟨id, fun h => h.ne⟩, Function.injective_id⟩⟩,
    ((isThresholdGraph_iff_forbidden _).mp ht).1⟩

-- The matching of two disjoint edges is itself a forbidden induced subgraph.
example : ¬(cycleGraph 4)ᶜ.IsThresholdGraph := by
  intro h; exact ((isThresholdGraph_iff_forbidden _).mp h).2.2 ⟨Embedding.refl⟩

-- The bounded integer representation also classifies the zero-weight-sum pairs
-- correctly when complementing. Negating the weights alone would miss ties.
example {V : Type*} [Fintype V] (G : SimpleGraph V) (h : G.IsThresholdGraph) :
    Gᶜ.IsThresholdGraph := by
  obtain ⟨w, _, hw⟩ := h.exists_bounded_int_weights
  refine ⟨fun v => -(w v : ℝ), -(1/2), fun a b hab => ?_⟩
  rw [compl_adj, and_iff_right hab, hw _ _ hab]
  change ¬(0 < w a + w b) ↔ -(1 / 2 : ℝ) < -(w a : ℝ) + -(w b : ℝ)
  constructor
  · intro hn
    have le : (w a : ℝ) + (w b : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hn
    linarith
  · intro hpos hsum
    have one : 1 ≤ w a + w b := hsum
    have real : (1 : ℝ) ≤ (w a : ℝ) + (w b : ℝ) := by exact_mod_cast one
    linarith

-- A star on an arbitrary finite vertex type passes the hereditary peeling test, not just
-- the test on the original graph. Deleting the center leaves an edgeless graph.
example {V : Type*} [Finite V] (v : V) (S : Set V) (hs : S.Nonempty) :
    ∃ x : S, ((starGraph v).induce S).IsIsolated x ∨ ((starGraph v).induce S).IsUniversal x := by
  classical
  apply ((starGraph v).isThresholdGraph_iff_peel.mp ?_) S hs
  refine ⟨fun u => if u = v then 1 else 0, 0, fun a b hab => ?_⟩
  rw [starGraph_adj, and_iff_right hab]
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]
