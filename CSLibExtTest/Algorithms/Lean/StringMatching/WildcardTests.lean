/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.Wildcard

/-!
# Tests for wildcard prefix matching

Concrete cases exercise matching and state transitions through an ordinary import.
-/

open Cslib.Algorithms.Lean.StringMatching.Wildcard

example : Atom.literal 'a' ≠ .literal 'b' := by decide

example : matchPattern ([] : List (Atom Char)) [] = true := rfl
example : matchPattern [] ['a'] = true := rfl
example : matchPattern [.literal 'a'] [] = false := rfl
example : matchPattern [.literal 'a'] ['a', 'b'] = true := by decide
example : matchPattern [.literal 'a'] ['b', 'a'] = false := by decide

-- A dollar sign and a star can also be passed as literal symbols.
example : matchPattern [.literal '$', .literal '*', .endOfInput] ['$', '*'] = true := by decide

example : matchPattern [.literal 'a', .endOfInput] ['a'] = true := by decide

-- The same literal prefix would succeed without the end anchor.
example : matchPattern [.literal 'a', .endOfInput] ['a', 'b'] = false := by decide

example : ¬ Matches [.literal 'a', .endOfInput] ['a', 'b'] := by
  intro h
  have hm := matchPattern_complete h
  exact Bool.noConfusion ((by decide :
    matchPattern [.literal 'a', .endOfInput] ['a', 'b'] = false).symm.trans hm)

-- An anchor in the middle still checks the remaining input at that position.
example : matchPattern [.endOfInput, .literal 'a'] [] = false := rfl
example : matchPattern [.endOfInput, .literal 'a'] ['a'] = false := by decide

example : matchPattern [.star, .endOfInput] ([] : List Char) = true := rfl

-- An anchored match must cross the first 'a' and use the later one.
example :
    matchPattern [.star, .star, .literal 'a', .endOfInput] ['a', 'b', 'a'] = true := by decide
example :
    matchPattern [.star, .star, .literal 'a', .endOfInput] ['a', 'b'] = false := by decide

-- The frozen source's alphabet, with literals distinguished from wildcard operators.
example :
    matchPattern [.literal (0x2a : UInt8), .star, .literal 0xff, .endOfInput]
      [0x2a, 0, 0xff] = true := by decide
example :
    matchPattern [.literal (0x2a : UInt8), .star, .literal 0xff, .endOfInput]
      [0x2a, 0xff, 0] = false := by decide

example : epsClosure [.star, .star, .literal 'x'] =
    [[.star, .star, .literal 'x'], [.star, .literal 'x'], [.literal 'x']] := rfl
example : epsClosure ([.endOfInput, .star] : List (Atom Char)) = [[.endOfInput, .star]] := rfl

example : consume 'a' [.literal 'a', .endOfInput] = [[.endOfInput]] := by decide
example : consume 'b' [.literal 'a'] = [] := by decide
example : consume 'a' [] = [[]] := rfl

example : acceptsEmpty ([.star, .endOfInput] : List (Atom Char)) = true := rfl
example : acceptsEmpty [.star, .literal 'a'] = false := rfl

-- Both live suffixes can consume the same literal and reach the empty state.
example : advance 'a' [[.star, .literal 'a'], [.literal 'a']] =
    [[.star, .literal 'a'], []] := by decide

example : runStates [[.literal 'a'], []] ['b'] = true := rfl
example : runStates [] ['a'] = false := by decide

example : Matches ([.star, .endOfInput] : List (Atom Char)) [] :=
  (acceptsEmpty_iff _).mp rfl

example : Matches [.star, .literal 'a'] ['a', 'b'] :=
  epsClosure_sound (q' := [.literal 'a']) (by decide) (.literal 'a' (.done ['b']))

example : Matches [.literal 'a', .endOfInput] ['a'] :=
  consume_sound (q' := [.endOfInput]) (by decide) (.endOfInput (.done []))

example : ∃ q₁ ∈ epsClosure [.star, .literal 'a'], ∃ q' ∈ consume 'a' q₁,
    Matches q' ([] : List Char) :=
  step_complete (.starZero (.literal 'a' (.done [])))

example : ∃ q ∈ [[.literal 'a'], []], Matches q ['b'] :=
  (runStates_iff _ _).mp rfl

example : Matches [.star, .literal 'a'] ['a', 'b'] :=
  (matchPattern_iff _ _).mp (by decide)

example : Matches [.literal 'a'] ['a', 'b'] :=
  matchPattern_sound _ _ (by decide)

example : matchPattern [.star, .literal 'a'] ['b', 'a'] = true :=
  matchPattern_complete (.starMore 'b' (.starZero (.literal 'a' (.done []))))

example : ['a', 'b'] <+: ['a', 'b', 'c'] :=
  (matchPattern_literals _ _).mp (by decide)

example : matchPattern [.star, .literal 'a', .endOfInput] ['b', 'c', 'a'] = true :=
  matchPattern_star_append [.literal 'a', .endOfInput] ['b', 'c'] ['a'] (by decide)

example : matchPattern [.endOfInput] ['a'] = false :=
  matchPattern_end ['a']
