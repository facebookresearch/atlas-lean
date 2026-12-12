/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BinaryNonsquares

/-! # Tests for unequal halves and binary nonsquares -/

open Cslib.Language

namespace CSLibExtTest.BinaryNonsquares

-- The two wrapping terminals need not match: 100 has middle bit 0.
example : [true, false, false] ∈ (binaryCenterGrammar false).language := by
  rw [binaryCenterGrammar_language]
  exact ⟨[true], [false], rfl, rfl⟩

-- In 001|000 only the last bit differs. The two centered words split as 00100|0.
example : [false, false, true, false, false, false] ∈ binaryUnequalHalves := by
  apply (mem_binaryUnequalHalves_iff_centers _).mpr
  refine ⟨true, false, by decide, Language.mem_mul.mpr
    ⟨[false, false, true, false, false], ?_, [false], ?_, rfl⟩⟩
  · rw [binaryCenterGrammar_language]
    exact ⟨[false, false], [false, false], rfl, rfl⟩
  · rw [binaryCenterGrammar_language]
    exact ⟨[], [], rfl, rfl⟩

-- A one-letter word answers (t) but not (q).
example : (¬ ∃ x : List Bool, [true] = x ++ x) ∧ [true] ∉ binaryUnequalHalves := by
  refine ⟨(binaryNonsquare_iff_odd_or_unequalHalves _).mpr (Or.inl rfl), ?_⟩
  rintro ⟨x, y, hlen, -, h⟩
  have hsum := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hsum
  omega

-- No doubled word qualifies, including the empty word and the nonconstant square 0101.
private theorem double_not_mem (x : List Bool) : x ++ x ∉ binaryUnequalHalves := fun h =>
  (binaryNonsquare_iff_odd_or_unequalHalves _).mpr (Or.inr h) ⟨x, rfl⟩

example : [] ∉ binaryUnequalHalves := double_not_mem []

example : [false, true, false, true] ∉ binaryUnequalHalves := double_not_mem [false, true]

example : ∃ g : ContextFreeGrammar Bool,
    g.language = {w | ∃ x y : List Bool, x.length = y.length ∧ x ≠ y ∧ w = x ++ y} :=
  binaryUnequalHalves_isContextFree

example : ∃ g : ContextFreeGrammar Bool, g.language = {w | ¬ ∃ x : List Bool, w = x ++ x} :=
  binaryNonsquares_isContextFree

end CSLibExtTest.BinaryNonsquares
