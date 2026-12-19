/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.DA.Repeated010

/-! # Acceptance and rejection tests for the four-state automaton for $(010)^*$ -/

open DFA

-- Zero blocks and two complete blocks.
example : [] ∈ repeated010.accepts := rfl
example : [false, true, false, false, true, false] ∈ repeated010.accepts := rfl

-- A wrong block of the right length: 011.
example : [false, true, true] ∉ repeated010.accepts := by
  change (3 : Fin 4) ≠ 0
  decide

-- A valid block followed by the proper prefix 01 of another block.
example : [false, true, false, false, true] ∉ repeated010.accepts := by
  change (2 : Fin 4) ≠ 0
  decide

-- The valid block at the end of 000010 cannot repair the earlier mismatch.
example : [false, false, false, false, true, false] ∉ repeated010.accepts := by
  change (3 : Fin 4) ≠ 0
  decide
