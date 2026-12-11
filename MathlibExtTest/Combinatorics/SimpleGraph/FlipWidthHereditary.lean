/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FlipWidthHereditary
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph MetaMathlibExt

private abbrev twoVertexComplete := (⊤ : SimpleGraph Bool)
private abbrev host := pathGraph 3

-- A copy of K₂ induced by vertices 0 and 1 of P₃; the missing vertex is 2.
private def embed : twoVertexComplete ↪g host where
  toFun b := if b then 1 else 0
  inj' := by decide
  map_rel_iff' := by decide

-- At vertex 0 of P₃, every one-part flip leaves an escape edge: to 1 if the pair of
-- parts is not toggled, to 2 if it is. Thus staying put evades any number of rounds.
private lemma neighbor_at_zero {next : SimpleGraph (Fin 3)} (h : host.IsKFlip next 1) :
    ∃ z, next.Adj 0 z := by
  obtain ⟨part, t, _, ht⟩ := h
  have he : host.Adj 0 1 := by decide
  have hn : ¬host.Adj 0 2 := by decide
  by_cases htoggle : t (part 0) (part 0)
  · refine ⟨2, (ht 0 2).2 ⟨by decide, fun h => hn (h.mpr ?_)⟩⟩
    simpa only [Subsingleton.elim (part 2) (part 0)] using htoggle
  · refine ⟨1, (ht 0 1).2 ⟨by decide, fun h => htoggle ?_⟩⟩
    simpa only [Subsingleton.elim (part 1) (part 0)] using h.mp he

private lemma evade {old : SimpleGraph (Fin 3)} {x : Fin 3} {r : ℕ∞}
    (h : host.FlipWinning r 1 old x) : x = 0 → False := by
  induction h with
  | @move old x next legal _ ih =>
    rintro rfl
    exact ih 0 ⟨.nil, by simp, by simp⟩ (neighbor_at_zero legal) rfl

private lemma edge_width (r : ℕ∞) : twoVertexComplete.flipWidth r = 1 := by
  have hf : twoVertexComplete.IsKFlip ⊥ 1 := by
    refine ⟨fun _ => 0, fun _ _ => True, ⟨fun _ _ _ => trivial⟩, ?_⟩
    simp [twoVertexComplete]
  refine le_antisymm ((twoVertexComplete.flipWidth_isLeast r).2 ⟨le_rfl, fun _ => .move ⊥ hf ?_⟩)
    (twoVertexComplete.flipWidth_isLeast r).1.1
  rintro _ _ ⟨_, h⟩; exact h.elim

-- The theorem is an inequality, not an equality: this proper induced copy witnesses a
-- strict drop at every radius, including zero and infinity.
example (r : ℕ∞) : twoVertexComplete.flipWidth r < host.flipWidth r := by
  refine lt_of_le_of_ne (embed.flipWidth_le r) ?_
  intro heq
  have hone : host.flipWidth r = 1 := heq.symm.trans (edge_width r)
  exact evade (hone ▸ (host.flipWidth_isLeast r).1.2 0) rfl

private def singleEdge : FinGraph := ⟨Bool, twoVertexComplete⟩
private def threePath : FinGraph := ⟨Fin 3, host⟩

-- The closure admits induced copies on other vertex types, not only literal subtypes.
example : singleEdge ∈ FinGraph.hereditaryClosure {threePath} :=
  ⟨threePath, rfl, ⟨embed⟩⟩

example : FinGraph.BoundedFlipWidth (FinGraph.hereditaryClosure {threePath}) := by
  apply (FinGraph.boundedFlipWidth_iff_hereditaryClosure _).mp
  intro r
  exact ⟨host.flipWidth r, fun G (hG : G = threePath) => hG ▸ le_rfl⟩
