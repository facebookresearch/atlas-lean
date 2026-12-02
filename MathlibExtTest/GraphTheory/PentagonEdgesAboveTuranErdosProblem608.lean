/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Regression tests for the four-block counterexample -/

namespace MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608Wanted

open Finset SimpleGraph

-- The three block pairs contribute 12 + 12 + 36 edges, and the clique contributes 36.
-- Count independently at order 20, with and without the first 12 edges.
example : (furediMalekiGraph 1 true).edgeFinset.card = 96 ∧
    (furediMalekiGraph 1 false).edgeFinset.card = 84 := by
  have h (keepAB : Bool) : 2 * (furediMalekiGraph 1 keepAB).edgeFinset.card =
      if keepAB then 192 else 168 := by
    rw [← sum_degrees_eq_twice_card_edges]
    simp_rw [← card_neighborFinset_eq_degree, ← card_map (f := Fin.valEmbedding),
      furediMalekiGraph_neighbor_indices]
    cases keepAB <;> decide +kernel
  have ht := h true
  have hf := h false
  simp only [↓reduceIte, Bool.false_eq_true] at ht hf
  omega

-- A representative AB edge is present only before deletion. The last block has
-- its clique edges in both graphs, but no loop.
example : (4 : ℕ) ∈ ((furediMalekiGraph 1 true).neighborFinset 0).map Fin.valEmbedding ∧
    (4 : ℕ) ∉ ((furediMalekiGraph 1 false).neighborFinset 0).map Fin.valEmbedding ∧
    (12 : ℕ) ∈ ((furediMalekiGraph 1 false).neighborFinset 11).map Fin.valEmbedding ∧
    (11 : ℕ) ∉ ((furediMalekiGraph 1 false).neighborFinset 11).map Fin.valEmbedding := by
  simp only [furediMalekiGraph_neighbor_indices]
  decide +kernel

-- Enumerate the three remaining actual vertices after the step 0 → 4, not block-label
-- walks. This independently checks that this edge cannot occur in a closed five-step walk.
private def adjacentAtOne (a b : Fin 20) : Prop :=
  b.val ∈ (if a.val < 4 then Ico 4 7
    else if a.val < 7 then Ico 0 4 ∪ Ico 7 11
    else if a.val < 11 then Ico 4 7 ∪ Ico 11 20
    else Ico 7 11 ∪ (Ico 11 20).erase a.val)

private instance : DecidableRel adjacentAtOne := fun a b => by
  unfold adjacentAtOne
  infer_instance

private theorem adjacentAtOne_of_adj {a b : Fin 20} (h : (furediMalekiGraph 1 true).Adj a b) :
    adjacentAtOne a b := by
  have hm : b.val ∈ ((furediMalekiGraph 1 true).neighborFinset a).map Fin.valEmbedding :=
    mem_map.mpr ⟨b, (mem_neighborFinset _ _ _).mpr h, rfl⟩
  rw [furediMalekiGraph_neighbor_indices] at hm
  exact hm

example (a b c : Fin 20) (ha : (furediMalekiGraph 1 true).Adj 4 a)
    (hab : (furediMalekiGraph 1 true).Adj a b) (hbc : (furediMalekiGraph 1 true).Adj b c) :
    ¬ (furediMalekiGraph 1 true).Adj c 0 := by
  have h : ∀ a b c : Fin 20, adjacentAtOne 4 a → adjacentAtOne a b → adjacentAtOne b c →
      ¬ adjacentAtOne c 0 := by decide +kernel
  intro hc
  exact h a b c (adjacentAtOne_of_adj ha) (adjacentAtOne_of_adj hab) (adjacentAtOne_of_adj hbc)
    (adjacentAtOne_of_adj hc)

example : ¬ pentagonEdgesAboveTuran := pentagonEdgesAboveTuran_refuted

end MathlibExt.GraphTheory.PentagonEdgesAboveTuranErdosProblem608Wanted
