/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.NumberTheory.OeisA113609.Statement

open OpenConjectures.NumberTheory.OeisA113609

example : IsPrimePowerOrOne 1 := by exact Or.inl rfl
example : IsPrimePowerOrOne 25 := by
  exact Or.inr ((isPrimePow_nat_iff 25).mpr ⟨5, 2, by decide, by decide, by decide⟩)
example : ¬ IsPrimePowerOrOne 6 := by
  simp only [IsPrimePowerOrOne, isPrimePow_nat_iff_bounded]
  decide

example : IsPrimePowerOrOne 27 ∧ ¬Nat.Prime 27 := by
  exact ⟨Or.inr ((isPrimePow_nat_iff 27).mpr ⟨3, 3, by decide, by decide, by decide⟩), by decide⟩
example (h : furtherCompositePrimePowerPair) : ∃ q, 1000000 ≤ q ∧ ¬q.Prime ∧ ¬(q+2).Prime := by
  obtain ⟨q, hq, _, _, hnp, hnp2⟩ := h
  exact ⟨q, hq, hnp, hnp2⟩
