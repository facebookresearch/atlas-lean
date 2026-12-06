/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ReversalMedianDefs

namespace MetaMathlibExt.Complexity.NPComplete.ReversalMedian

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ReversalMedianInstance) :
    reversalMedianDec (bitEncode i) = true ↔ WellFormed i ∧ ReversalMedianFeasible i := by
  simp [reversalMedianDec, bitDecode_bitEncode]

/-- The one-gene genome with gene `0` in orientation `o` (`true` is `-`). -/
private abbrev g (o : Bool) : SignedPerm := [(0, o)]

/-- A one-gene genome is a signed permutation of the one gene. -/
private theorem sp (o : Bool) : IsSignedPerm 1 (g o) := List.Perm.refl _

/-- Three copies of `+0` are their own median with no reversals. -/
example : reversalMedianDec (bitEncode ((1, g false, g false, g false, 0) :
    ReversalMedianInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨sp _, sp _, sp _⟩, g false, sp _, [], [], [],
    by simp [AreReversals], by simp [AreReversals], by simp [AreReversals], rfl, rfl, rfl,
    le_rfl⟩

/-- With no reversals allowed every genome equals the median, but `+0` and `-0` differ. -/
private theorem flip_infeasible : ¬ ReversalMedianFeasible
    ((1, g false, g true, g false, 0) : ReversalMedianInstance) := by
  rintro ⟨σ, -, r₁, r₂, r₃, -, -, -, h₁, h₂, -, hK⟩
  have e₁ : r₁ = [] := List.length_eq_zero_iff.1 (by change _ ≤ 0 at hK; omega)
  have e₂ : r₂ = [] := List.length_eq_zero_iff.1 (by change _ ≤ 0 at hK; omega)
  subst e₁ e₂
  simp only [applyReversals, List.foldl_nil] at h₁ h₂
  exact absurd (h₁.symm.trans h₂) (by decide)

/-- The decision problem rejects that instance, which is well formed. -/
example : reversalMedianDec (bitEncode ((1, g false, g true, g false, 0) :
    ReversalMedianInstance)) = false := by
  cases hd : reversalMedianDec (bitEncode ((1, g false, g true, g false, 0) :
      ReversalMedianInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 flip_infeasible

/-- One reversal suffices with bound `1`: reversing position `0` flips `+0` to `-0`. -/
example : ReversalMedianFeasible ((1, g false, g true, g false, 1) : ReversalMedianInstance) :=
  ⟨g false, sp _, [], [(0, 0)], [], by simp [AreReversals], by simp [AreReversals],
    by simp [AreReversals], rfl, rfl, rfl, le_rfl⟩

/-- A reversal reverses its segment and flips each gene in it: `ρ(0, 1)` turns `+0 +1 +2` into
`-1 -0 +2`. -/
example : reversal [(0, false), (1, false), (2, false)] 0 1 = [(1, true), (0, true), (2, false)] :=
  rfl

/-- Reversals must lie inside the genome: `(0, 1)` is not a reversal of a one-gene genome. -/
example : ¬ AreReversals 1 [(0, 1)] := by simp [AreReversals]

/-- Malformed: gene `0` twice in a two-gene genome. Reversals keep the genes of the median, so
such a genome is never reached; `WellFormed` rejects it. -/
example : ¬ WellFormed ((2, [(0, false), (0, false)], [(0, false), (1, false)],
    [(0, false), (1, false)], 2) : ReversalMedianInstance) := fun h =>
  absurd h.1 (by unfold IsSignedPerm; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : reversalMedianDec [true] = false := by
  have h : bitDecode (α := ReversalMedianInstance) [true] = none := rfl
  simp [reversalMedianDec, h]

end MetaMathlibExt.Complexity.NPComplete.ReversalMedian
