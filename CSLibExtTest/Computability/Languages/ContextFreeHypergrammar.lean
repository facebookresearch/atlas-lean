/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFreeHypergrammar

/-! # Tests for context-free hypergrammars, their semantics and their encoding -/

namespace Cslib.Language.ContextFreeHypergrammar

/-! ## Padding: anywhere in a padded word, only at the end of a word assignment -/

-- Padding may be inserted in the interior (and at the front) of a word.
example : [some 1, none, some 2] ∈ padInsert [1, 2] := by simp [padInsert]
example : [none, some 1, some 2, none] ∈ padInsert [1, 2] := by simp [padInsert]

-- Padding never reorders or drops letters.
example : [some 2, some 1] ∉ padInsert [1, 2] := by simp [padInsert]
example : [some 1] ∉ padInsert [1, 2] := by simp [padInsert]

/-- The letters of a two-variable word assignment, as pairs. -/
private def pairs (w : List (Fin 2 → Option ℕ)) : List (Option ℕ × Option ℕ) :=
  w.map fun f => (f 0, f 1)

-- The word assignment pads a shorter row only at its end.
example : pairs (wordAssignment 2 [[some 1, some 2], [some 3]]) =
    [(some 1, some 3), (some 2, none)] := by
  decide

-- An interior padding symbol already in a row is kept in place.
example : pairs (wordAssignment 2 [[some 1, some 2], [none, some 3]]) =
    [(some 1, none), (some 2, some 3)] := by
  decide

-- The length is the maximum over every supplied row, rows past `k` included: with one
-- variable, an unused second row of length one yields one all-padding letter.
example : (wordAssignment (T := ℕ) 1 [[], [some 4]]).map (fun f => f 0) = [none] := by decide

-- A missing row reads as all padding.
example : pairs (wordAssignment 2 [[some 1]]) = [(some 1, none)] := by decide

example : wordAssignment (T := ℕ) 3 [] = [] := by decide

/-! ## Satisfaction of the empty language -/

/-- A hypergrammar with one variable, quantified by `q`, and no rules. -/
private def oneVar (q : Bool) : CFHG ℕ := decode ([q], 1, 0, [])

-- Under a leading existential the empty language is not satisfied: there is no word to pick.
example (G : CFHG ℕ) (qs : List Bool) (u : List (List (Option ℕ))) :
    ¬ sat G (0 : Language ℕ) (true :: qs) u := by
  simp [sat, Language.notMem_zero]

-- Under a leading universal it is satisfied vacuously.
example (G : CFHG ℕ) (qs : List Bool) (u : List (List (Option ℕ))) :
    sat G (0 : Language ℕ) (false :: qs) u := by
  simp [sat, Language.notMem_zero]

example : derives (oneVar false) (0 : Language ℕ) := by
  simp [derives, oneVar, decode, sat, Language.notMem_zero]

example : ¬ derives (oneVar true) (0 : Language ℕ) := by
  simp [derives, oneVar, decode, sat, Language.notMem_zero]

-- The hyperlanguage still excludes the empty language that a `∀` condition derives.
example : (0 : Language ℕ) ∉ hyperlanguage (oneVar false) := by
  rintro ⟨⟨w, hw⟩, -⟩
  exact Language.notMem_zero w hw

example : IsExistsStar (oneVar true) := by
  simp [IsExistsStar, oneVar, decode]

example : ¬ IsExistsStar (oneVar false) := by
  simp [IsExistsStar, oneVar, decode]

/-! ## Decoding and well-formedness -/

-- `decodeTuple` reads entry `j` for variable `j`, padding missing entries and ignoring extra ones.
example : (decodeTuple 3 [(true, 7), (false, 9)] 0, decodeTuple 3 [(true, 7), (false, 9)] 1,
    decodeTuple 3 [(true, 7), (false, 9)] 2) = (some 7, none, none) := rfl
example : decodeTuple 1 [(true, 7), (true, 8)] 0 = some 7 := rfl

-- Tag `0` decodes the payload as a terminal tuple.
example : decodeSymbol 1 (0, [(true, 5)]) = Symbol.terminal (decodeTuple 1 [(true, 5)]) := rfl

-- A positive tag decodes to a nonterminal whatever its payload.
example : decodeSymbol 1 (1, [(true, 5)]) = Symbol.nonterminal 0 := rfl
example : decodeSymbol 1 (3, []) = Symbol.nonterminal 2 := rfl

/-- An encoding whose only rule uses a nonterminal symbol with a nonempty payload. -/
private def payloadOnNonterminal : EncCFHG := ([true], 1, 0, [(0, [(1, [(true, 5)])])])

-- Decoding accepts it: the symbol becomes the nonterminal `0`.
example : payloadOnNonterminal.2.2.2.map (decodeRule 1) = [⟨0, [Symbol.nonterminal 0]⟩] := rfl

-- `WellFormed` rejects it.
example : ¬ WellFormed payloadOnNonterminal := by
  simp [WellFormed, payloadOnNonterminal]

-- The same rule with an empty payload is well formed.
example : WellFormed ([true], 1, 0, [(0, [(1, [])])]) := by
  simp [WellFormed]

-- A terminal tuple must have one entry per variable.
example : ¬ WellFormed ([true, true], 1, 0, [(0, [(0, [(true, 5)])])]) := by
  simp [WellFormed]

-- The declared nonterminal count bounds the start symbol only in `WellFormed`, not in `decode`.
example : (decode ([true], 0, 3, [])).hat.initial = (3 : ℕ) := rfl
example : ¬ WellFormed ([true], 0, 3, []) := by simp [WellFormed]

-- `decodeRule` keeps the left-hand side and the order of the right-hand side.
example : decodeRule 1 (2, [(0, [(true, 1)]), (4, [])]) =
    ⟨2, [Symbol.terminal (decodeTuple 1 [(true, 1)]), Symbol.nonterminal 3]⟩ := rfl

-- `decode` reads the variables and quantifiers from the prefix.
example : (decode ([true, false], 1, 0, [])).k = 2 := rfl
example : (decode ([true, false], 1, 0, [])).quants ⟨1, by decide⟩ = false := rfl

-- Tuple letters get decidable equality from Mathlib's instance for functions on a finite type.
example : DecidableEq (Fin 2 → Option ℕ) := Fintype.decidablePiFintype

end Cslib.Language.ContextFreeHypergrammar
