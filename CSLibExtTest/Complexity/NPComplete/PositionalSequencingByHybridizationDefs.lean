/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PositionalSequencingByHybridizationDefs

namespace MetaMathlibExt.Complexity.NPComplete.PositionalSequencingByHybridization

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PositionalSequencingByHybridizationInstance) :
    positionalSequencingByHybridizationDec (bitEncode i) = true ↔
      WellFormed i ∧ PositionalSequencingByHybridizationFeasible i := by
  simp [positionalSequencingByHybridizationDec, bitDecode_bitEncode]

/-- The 1-spectrum of `[0, 1]`: `[0]` at position `0` and `[1]` at position `1`. -/
private abbrev twoLetters : PositionalSequencingByHybridizationInstance :=
  (1, [([0], [0]), ([1], [1])])

/-- `kmers 1` lists the letters, and `kmers 2` the adjacent pairs. -/
example : kmers 1 [0, 1, 2] = [[0], [1], [2]] ∧ kmers 2 [0, 1, 2] = [[0, 1], [1, 2]] :=
  ⟨rfl, rfl⟩

/-- The string `[0, 1]` has this spectrum, each letter at an allowed position. -/
private theorem twoLetters_feasible : PositionalSequencingByHybridizationFeasible twoLetters :=
  ⟨[0, 1], by decide, by decide, by decide⟩

/-- The reverse string `[1, 0]` has the same spectrum but puts `[0]` at position `1`. -/
example : ¬ ∀ j < [1, 0].length + 1 - twoLetters.1, ∀ e ∈ twoLetters.2,
    e.1 = ([1, 0].drop j).take twoLetters.1 → j ∈ e.2 := by
  decide

/-- The only string with 1-spectrum `[[0]]` is `[0]`, and no position is allowed for it. -/
private theorem nowhere_infeasible :
    ¬ PositionalSequencingByHybridizationFeasible (1, [([0], [])]) := by
  rintro ⟨X, -, hp, hpos⟩
  have hl := hp.length_eq
  simp only [kmers, List.length_map, List.length_range, List.length_singleton] at hl
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (show X.length = 1 by omega)
  have hk : kmers 1 [c] = [[c]] := rfl
  rw [hk] at hp
  have hc : [c] = [0] := by simpa using hp
  have := hpos 0 (by simp) ([0], []) (by simp) (by rw [← hc]; rfl)
  simp at this

/-- The decision problem accepts the encoding of `twoLetters`. -/
example : positionalSequencingByHybridizationDec (bitEncode twoLetters) = true := by
  have hw : WellFormed twoLetters := by unfold WellFormed; decide
  simp [positionalSequencingByHybridizationDec, bitDecode_bitEncode, hw, twoLetters_feasible]

/-- It rejects the encoding of the well-formed instance whose one string has no allowed
position. -/
example : WellFormed ((1, [([0], [])]) : PositionalSequencingByHybridizationInstance) ∧
    positionalSequencingByHybridizationDec
      (bitEncode ((1, [([0], [])]) : PositionalSequencingByHybridizationInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [positionalSequencingByHybridizationDec, bitDecode_bitEncode, nowhere_infeasible]

/-- Malformed: the allowed position `5` lies past the spectrum, though `[0]` is feasible. -/
example : PositionalSequencingByHybridizationFeasible (1, [([0], [0, 5])]) ∧
    ¬ WellFormed ((1, [([0], [0, 5])]) : PositionalSequencingByHybridizationInstance) :=
  ⟨⟨[0], by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: two copies of `[0]` with different allowed positions, a letter `4`, `p = 0`, or a
string of the wrong length. -/
example : ¬ WellFormed ((1, [([0], [0]), ([0], [1])]) :
      PositionalSequencingByHybridizationInstance) ∧
    ¬ WellFormed ((1, [([4], [0])]) : PositionalSequencingByHybridizationInstance) ∧
    ¬ WellFormed ((0, [([], [0])]) : PositionalSequencingByHybridizationInstance) ∧
    ¬ WellFormed ((1, [([0, 1], [0])]) : PositionalSequencingByHybridizationInstance) := by
  unfold WellFormed
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : positionalSequencingByHybridizationDec [true] = false := by
  have h : bitDecode (α := PositionalSequencingByHybridizationInstance) [true] = none := rfl
  simp [positionalSequencingByHybridizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.PositionalSequencingByHybridization
