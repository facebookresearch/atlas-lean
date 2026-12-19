/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CuspWidthsOfTheNineLetterAction

open Matrix ModularGroup Equiv MetaMathlibExt
open scoped MatrixGroups

example : ∃ f : SL(2, ℤ) →* Perm (Fin 9),
    ((MulAction.stabilizer (Perm (Fin 9)) (7 : Fin 9)).comap f).index = 9 := by
  obtain ⟨f, _, _, _, idx, _⟩ :=
    cusp_widths_and_explicit_noncongruence_witnesses_for_conrads_nine_letter_action
  exact ⟨f, idx⟩
