/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChainGraphCompletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ChainGraphCompletionInstance) :
    chainGraphCompletionDec (bitEncode i) = true ↔ WellFormed i ∧ ChainGraphCompletionFeasible i := by
  simp [chainGraphCompletionDec, bitDecode_bitEncode]

/-- A single edge is already a chain graph. -/
example :
    chainGraphCompletionDec
        (bitEncode ((1, 1, [(0, 0)], 0) : ChainGraphCompletionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Edges _, subset_rfl, by simp,
    fun u v => by rw [Subsingleton.elim u v]; exact Or.inl fun _ h => h⟩

/-- The matching `0 - 0`, `1 - 1` is not a chain graph, and the bound `0` allows no added
edge. -/
example :
    WellFormed ((2, 2, [(0, 0), (1, 1)], 0) : ChainGraphCompletionInstance) ∧
      chainGraphCompletionDec
        (bitEncode ((2, 2, [(0, 0), (1, 1)], 0) : ChainGraphCompletionInstance)) = false := by
  have hf : ¬ ChainGraphCompletionFeasible
      ((2, 2, [(0, 0), (1, 1)], 0) : ChainGraphCompletionInstance) := by
    rintro ⟨F, hEF, hK, hc⟩
    have hFE : F ⊆ Edges ((2, 2, [(0, 0), (1, 1)], 0) : ChainGraphCompletionInstance) := by
      intro e he
      by_contra h
      have := Finset.card_pos.2 ⟨e, Finset.mem_sdiff.2 ⟨he, h⟩⟩
      exact absurd hK (by simp only at hK ⊢; omega)
    have h00 : ((0, 0) : Fin 2 × Fin 2) ∈ F := hEF (by decide)
    have h11 : ((1, 1) : Fin 2 × Fin 2) ∈ F := hEF (by decide)
    rcases hc 0 1 with h | h
    · exact absurd (hFE (h 0 h00)) (by decide)
    · exact absurd (hFE (h 1 h11)) (by decide)
  exact ⟨by unfold WellFormed; decide,
    by simp [chainGraphCompletionDec, bitDecode_bitEncode, hf]⟩

/-- An edge endpoint outside its side is malformed. -/
example : ¬ WellFormed ((1, 1, [(0, 1)], 0) : ChainGraphCompletionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : chainGraphCompletionDec [true] = false := by
  have h : bitDecode (α := ChainGraphCompletionInstance) [true] = none := rfl
  simp [chainGraphCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
