/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FlipWidthComplement
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph

-- A complete graph of any order has width one at every radius: the complement of an
-- edgeless graph inherits its width, including on the empty vertex type.
example {V : Type*} [Finite V] (r : ℕ∞) : (⊤ : SimpleGraph V).flipWidth r = 1 := by
  let E := (⊥ : SimpleGraph V)
  have hf : E.IsKFlip E 1 := by
    refine ⟨fun _ => 0, fun _ _ => False, ⟨fun _ _ h => h⟩, ?_⟩
    simp [E]
  have h := E.flipWidth_isLeast r
  have he : E.flipWidth r = 1 := le_antisymm (h.2 ⟨le_rfl, fun _ => .move E hf
    (fun _ _ ⟨_, ha⟩ => ha.elim)⟩) h.1.1
  simpa only [E, compl_bot] using (E.flipWidth_compl r).trans he

private abbrev threePath := pathGraph 3

-- Whatever the one-part flip, vertex 0 is joined to 1 or to 2. A stationary runner at
-- vertex 0 therefore defeats every one-part strategy, regardless of the previous graph.
private lemma escapeEdge {N : SimpleGraph (Fin 3)} (hn : threePath.IsKFlip N 1) :
    ∃ z, N.Adj 0 z := by
  obtain ⟨f, t, _, ht⟩ := hn
  by_cases h : t (f 0) (f 1)
  · refine ⟨2, (ht 0 2).2 ⟨by decide, fun hiff => ?_⟩⟩
    exact (by decide : ¬threePath.Adj 0 2) (hiff.mpr (Subsingleton.elim (f 1) (f 2) ▸ h))
  · exact ⟨1, (ht 0 1).2 ⟨by decide, fun hiff => h (hiff.mp (by decide))⟩⟩

private lemma evades {N : SimpleGraph (Fin 3)} {x : Fin 3}
    (h : threePath.FlipWinning 1 1 N x) : x = 0 → False := by
  induction h with
  | move _ hn _ ih =>
    rintro rfl
    exact ih 0 ⟨.nil, by simp, by simp⟩ (escapeEdge hn) rfl

-- The runner starts at the middle of P₃. In its complement the middle is isolated;
-- in P₃ it can reach the permanent escape vertex 0. One must not identify these two
-- initial positions merely because the flipper has the same available announcements.
example : threePath.FlipWinning 1 1 threePathᶜ 1 ∧ ¬threePath.FlipWinning 1 1 threePath 1 := by
  have hcenter : ∀ w, ¬threePathᶜ.Adj 1 w := by decide
  constructor
  · have hf : threePath.IsKFlip threePathᶜ 1 := by
      refine ⟨fun _ => 0, fun _ _ => True, ⟨fun _ _ _ => trivial⟩, ?_⟩
      simp [compl_adj]
    refine .move threePathᶜ hf ?_
    rintro w ⟨p, _, _⟩ ⟨z, hz⟩
    cases p with
    | nil => exact (hcenter z hz).elim
    | cons e _ => exact (hcenter _ e).elim
  · intro h
    cases h with
    | move N hn answer =>
      let p : threePath.Walk 1 0 := .cons (by decide) .nil
      exact evades (answer 0 ⟨p, by simp [p], by simp [p]⟩ (escapeEdge hn)) rfl
