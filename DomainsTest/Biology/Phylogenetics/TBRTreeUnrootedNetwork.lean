/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TBRTreeUnrootedNetwork

/-! # Tests for unrooted network surgery -/

open Phylogenetics.UnrootedTBR

private def singleEdge : Diagram Bool where
  graph := {
    Vertex := Bool
    Edge := Unit
    vertexFintype := inferInstance
    edgeFintype := inferInstance
    vertexDecEq := inferInstance
    edgeDecEq := inferInstance
    end₁ := fun _ => false
    end₂ := fun _ => true }
  label := id

private def segment := (singleEdge.subdivide ()).subdivide none

-- Both subdivisions can occur along the very same original edge. The inserted edge then
-- parallels one of its segments rather than disappearing into a simple graph adjacency.
private def burl := segment.insertEdge (some none) none

example : burl.graph.end₁ none = burl.graph.end₁ (some (some none)) ∧
    burl.graph.end₂ none = burl.graph.end₂ (some (some none)) := by decide

example : (none : burl.graph.Edge) ≠ some (some none) := by decide

private theorem singleEdge_tier : singleEdge.surplus = 0 := by
  change (Nat.card Unit : ℤ) - Nat.card Bool + 1 = 0
  simp [Nat.card_eq_fintype_card]

example : burl.surplus = 1 := by
  simpa only [burl, segment, Diagram.surplus_insertEdge, Diagram.surplus_subdivide,
    singleEdge_tier] using (show (0 : ℤ) + 1 = 1 by decide)

example {X : Type} {k : ℕ} {N T : Network X} (h : Sequence (fun _ => True) k N T)
    (hT : T.val.surplus = 0) (hN : N.val.surplus = k) : Sequence (· = .delete) k N T :=
  h.deletions_of_tight (by rw [hT, zero_add, hN])
