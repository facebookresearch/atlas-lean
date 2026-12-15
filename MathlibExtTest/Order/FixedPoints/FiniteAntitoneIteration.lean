/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FixedPoints.FiniteAntitoneIteration
import Mathlib.Data.Fin.Basic

open Function

namespace Order

private def flipTwo (x : Fin 2) : Fin 2 := if x.val = 0 then 1 else 0

private theorem flipTwo_antitone : Antitone flipTwo := by
  intro a b h
  change a.val ≤ b.val at h
  unfold flipTwo
  split <;> split <;> first | decide | omega

-- The settled pair is genuinely periodic rather than a single fixed value.
example : ∃ k < 2, ∀ n ≥ k,
    flipTwo^[2 * n] (⊥ : Fin 2) = 0 ∧ flipTwo^[2 * n + 1] (⊥ : Fin 2) = 1 := by
  obtain ⟨k, hk, lo, hi, _, _, bounds, stable⟩ :=
    antitone_iterates_stabilize_of_fintype flipTwo_antitone
  have h₀ : flipTwo (flipTwo (0 : Fin 2)) = 0 := by decide
  have h₁ : flipTwo (flipTwo (1 : Fin 2)) = 1 := by decide
  have eqLo : lo = 0 := le_antisymm (bounds 0 h₀).1 (Fin.zero_le lo)
  have eqHi : hi = 1 := le_antisymm (by omega) (bounds 1 h₁).2
  refine ⟨k, by simpa using hk, ?_⟩
  intro n hn
  simpa only [eqLo, eqHi] using stable n hn

private def forceOne (_ : Fin 2) : Fin 2 := 1

-- The monotone bound cannot uniformly be reduced to zero rounds on Fin 2.
example : forceOne^[0] (⊥ : Fin 2) ≠ forceOne^[1] (⊥ : Fin 2) := by decide

end Order
