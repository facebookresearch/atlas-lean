/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.PDA.ParenthesisStackOutcomes

/-! # Prefix underflow is not a blank self-loop -/

namespace CSLibExtTest.ParenthesisStackOutcomes

open ParenthesisStack

-- ()() is balanced although it is not a single block of opens followed by closes.
example : step^[4] ([false,true,false,true],[false]) = ([],[false]) ∧
    step^[5] ([false,true,false,true],[false]) = ([],[]) := by decide

-- ())( has equal final totals. The second close is the first unmatched one. The machine
-- pops its bottom *without consuming that close*, then remains halted with both bits unread.
example : step^[3] ([false,true,true,false],[false]) = ([true,false],[]) ∧
    step^[8] ([false,true,true,false],[false]) = ([true,false],[]) := by decide

-- (() leaves one opening marker at the blank forever, rather than halting with empty stack.
example : step^[3] ([false,false,true],[false]) = ([],[true,false]) ∧
    step^[9] ([false,false,true],[false]) = ([],[true,false]) := by decide

example : step ([],[false]) = ([],[]) := rfl

end CSLibExtTest.ParenthesisStackOutcomes
