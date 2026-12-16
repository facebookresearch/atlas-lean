/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KSSatOccurrenceThresholdDefs

namespace MetaMathlibExt.Complexity.NPComplete.KSSatOccurrenceThreshold

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (k s : ℕ) (φ : CNF) :
    kSSatDec k s (bitEncode φ) = true ↔
      IsKSFormula k s φ ∧ CNFSat φ := by
  simp [kSSatDec, bitDecode_bitEncode]

/-- The one-clause formula `x₀` is a `(1, 1)`-formula and satisfiable: accepted. -/
example : kSSatDec 1 1 (bitEncode ([[(0, true)]] : CNF)) = true :=
  (dec_bitEncode _ _ _).2 ⟨⟨by decide, fun x => by
    by_cases hx : x = 0 <;> simp [hx]⟩, ⟨fun _ => true, by simp⟩⟩

/-- `x₀ ∧ ¬x₀` is a `(1, 2)`-formula (`x₀` occurs in two clauses) and unsatisfiable: rejected. -/
example : IsKSFormula 1 2 [[(0, true)], [(0, false)]] ∧
    kSSatDec 1 2 (bitEncode ([[(0, true)], [(0, false)]] : CNF)) = false := by
  have hk : IsKSFormula 1 2 [[(0, true)], [(0, false)]] := ⟨by decide, fun x => by
    by_cases hx : x = 0 <;> simp [hx]⟩
  have hu : ¬ CNFSat [[(0, true)], [(0, false)]] := by
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hxb, h⟩ := hv _ (List.mem_cons_self ..)
    obtain ⟨y, c, hyc, h'⟩ := hv [(0, false)] (by simp)
    simp at hxb hyc
    obtain ⟨rfl, rfl⟩ := hxb
    obtain ⟨rfl, rfl⟩ := hyc
    simp [h] at h'
  refine ⟨hk, ?_⟩
  cases h : kSSatDec 1 2 (bitEncode ([[(0, true)], [(0, false)]] : CNF))
  · rfl
  · exact absurd ((dec_bitEncode _ _ _).1 h).2 hu

/-- The occurrence bound counts clauses: the same formula is not a `(1, 1)`-formula. -/
example : ¬ IsKSFormula 1 1 [[(0, true)], [(0, false)]] := fun h =>
  absurd (h.2 0) (by decide)

/-- A clause repeating a variable is malformed, although `x₀ ∨ ¬x₀` is satisfiable. -/
example : CNFSat [[(0, true), (0, false)]] ∧ ¬ IsKSFormula 2 1 [[(0, true), (0, false)]] :=
  ⟨⟨fun _ => true, by simp⟩, fun h => absurd (h.1 _ (List.mem_singleton_self _)).2 (by decide)⟩

/-- A clause of the wrong length is malformed, although it is satisfiable. -/
example : CNFSat [[(0, true)]] ∧ ¬ IsKSFormula 2 1 [[(0, true)]] :=
  ⟨⟨fun _ => true, by simp⟩, fun h => absurd (h.1 _ (List.mem_singleton_self _)).1 (by decide)⟩

/-- The empty clause is unsatisfiable, so `kSThreshold 0` is a supremum over the empty set, `0`. -/
example : ¬ CNFSat [[]] := fun ⟨_, h⟩ => by simpa using h [] (by simp)

/-- A lone continuation bit is a truncated instance encoding. -/
example (k s : ℕ) : kSSatDec k s [true] = false := by
  have h : bitDecode (α := CNF) [true] = none := rfl
  simp [kSSatDec, h]

end MetaMathlibExt.Complexity.NPComplete.KSSatOccurrenceThreshold
