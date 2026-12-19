/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoCenterRadialParity
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (C : Finset (Fin 3)) (hc : C.Nonempty) (hn : (univ \ C).Nonempty) (h : ℕ → ℝ)
    (rad : ∀ S T : Finset (Fin 3),
      (S.card : ℤ) + C.card - 2 * (S ∩ C).card = (T.card : ℤ) + C.card - 2 * (T ∩ C).card →
      h S.card = h T.card) : h 0 = h 2 ∧ h 1 = h 3 := by
  have e := (two_center_radial_parity C hc hn h).2.mp rad
  exact ⟨e 0 2 (by decide) (by decide) (by decide), e 1 3 (by decide) (by decide) (by decide)⟩
