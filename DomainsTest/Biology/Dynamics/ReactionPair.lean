/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ReactionPair
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Tests of the ordered sum and the quotient by gain -/

open ReactionNetworkAlgebra ReactionNetworkAlgebra.ReactionPair

-- One coordinate has a deficit, the other a surplus. Truncation in both directions matters.
example : (⟨![2, 0], ![1, 4]⟩ : ReactionPair (Fin 2)) * ⟨![3, 1], ![0, 2]⟩ =
    ⟨![4, 0], ![0, 5]⟩ := by apply ReactionPair.ext <;> funext i <;> fin_cases i <;> rfl

-- Catalytic offsets disappear in the quotient but not in the original monoid.
example : (Con.ker (gain (S := Unit))).mk' ⟨fun _ => 3, fun _ => 2⟩ =
    (Con.ker gain).mk' ⟨fun _ => 1, fun _ => 0⟩ := by
  apply Quotient.sound
  rfl

-- The source assumes positive dimension: with no species even ordered composition commutes.
example (r s : ReactionPair (Fin 0)) : r * s = s * r := by
  apply ReactionPair.ext <;> funext i <;> exact i.elim0
