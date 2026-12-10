/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.ErdosProblem590RamseyOmega2Holds
import Mathlib.Tactic.NormNum

/-!
# Tests for the `ω²` Ramsey theorem

The complete bipartite graph separating the first `ω` block from the remaining
blocks has cliques of size at most two. Applying the theorem in both color orders
forces, respectively, a red `ω²` clique and a blue triangle.

Source: Erdős Problems #590, https://www.erdosproblems.com/590.
-/

open Cardinal Ordinal
open MathlibExt.Combinatorics.ErdosProblem590Wanted

namespace MathlibExtTest.Combinatorics.ErdosProblem590RamseyOmega2Holds

private abbrev V := (ω ^ 2 : Ordinal.{0}).ToType

private noncomputable def color (v : V) : Bool := decide (v.toOrd < ω)

private noncomputable def cross : SimpleGraph V where
  Adj x y := color x ≠ color y
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

private theorem clique_card_le_two {s : Set V} (hs : cross.IsClique s) : #s ≤ 2 := by
  rw [← Cardinal.mk_bool]
  refine Cardinal.mk_le_of_injective (f := fun x : s ↦ color x.val) ?_
  intro x y h
  apply Subtype.ext
  by_contra hne
  exact hs x.property y.property hne h

example : ∃ s : Set V, crossᶜ.IsClique s ∧ typeLT s = (ω ^ 2 : Ordinal.{0}) := by
  rcases ramseyOmega2_holds crossᶜ cross isCompl_compl.symm with h | ⟨s, hs, hcard⟩
  · exact h
  · have hle := clique_card_le_two hs
    rw [hcard] at hle
    norm_num at hle

example : ∃ s : Set V, crossᶜ.IsClique s ∧ #s = 3 := by
  rcases ramseyOmega2_holds cross crossᶜ isCompl_compl with ⟨s, hs, htype⟩ | h
  · have hcard : #s = ℵ₀ := by
      simpa [pow_two, Cardinal.aleph0_mul_aleph0] using congrArg Ordinal.card htype
    have hle := clique_card_le_two hs
    exact ((not_le_of_gt (Cardinal.natCast_lt_aleph0 (n := 2))) (hcard ▸ hle)).elim
  · exact h

end MathlibExtTest.Combinatorics.ErdosProblem590RamseyOmega2Holds
