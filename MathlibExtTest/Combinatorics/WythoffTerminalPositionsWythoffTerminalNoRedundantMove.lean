/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalPositionsWythoffTerminalNoRedundantMove

namespace MathlibExtTest.Combinatorics.WythoffTerminalPositionsWythoffTerminalNoRedundantMove

open MetaMathlibExt

/-- For `1 ≤ ℓ ≤ 4` and a move vector `v` equal to `(i, 0)`, `(0, i)` or `(i, i)` with `i > 0`,
once the moves by `v` are removed from `K^ℓ`, some position outside the predicted P-positions
has no remaining move into them, so that set is no longer absorbing. -/
private theorem not_absorbing_without (ℓ : ℕ) (h₁ : 1 ≤ ℓ) (h₄ : ℓ ≤ 4) (v : ℕ × ℕ)
    (hv : ∃ i, 0 < i ∧ (v = (i, 0) ∨ v = (0, i) ∨ v = (i, i))) :
    ¬∀ x ∉ wythoffTerminalPSet ℓ, ∃ y ∈ wythoffTerminalPSet ℓ,
      wythoffTerminalMove ℓ x y ∧ ¬(y.1 + v.1 = x.1 ∧ y.2 + v.2 = x.2) := by
  intro h
  obtain ⟨x, hx, hall⟩ := wythoffTerminal_no_redundant_move ℓ h₁ h₄ v hv
  obtain ⟨y, hy, hm, hne⟩ := h x hx
  exact hne (hall y hy hm)

-- Removing one pile: the moves taking 3 tokens from the first pile in `K^2`.
example : ¬∀ x ∉ wythoffTerminalPSet 2, ∃ y ∈ wythoffTerminalPSet 2,
    wythoffTerminalMove 2 x y ∧ ¬(y.1 + 3 = x.1 ∧ y.2 = x.2) :=
  not_absorbing_without 2 (by norm_num) (by norm_num) (3, 0) ⟨3, by norm_num, Or.inl rfl⟩

-- Removing one pile: the moves taking 5 tokens from the second pile in `K^4`.
example : ¬∀ x ∉ wythoffTerminalPSet 4, ∃ y ∈ wythoffTerminalPSet 4,
    wythoffTerminalMove 4 x y ∧ ¬(y.1 = x.1 ∧ y.2 + 5 = x.2) :=
  not_absorbing_without 4 (by norm_num) le_rfl (0, 5) ⟨5, by norm_num, Or.inr (Or.inl rfl)⟩

-- A diagonal move shorter than the terminal level: `(2, 2)` in `K^3`.
example : ∃ x ∉ wythoffTerminalPSet 3, ∀ y ∈ wythoffTerminalPSet 3,
    wythoffTerminalMove 3 x y → y.1 + 2 = x.1 ∧ y.2 + 2 = x.2 :=
  wythoffTerminal_no_redundant_move 3 (by norm_num) (by norm_num) (2, 2)
    ⟨2, by norm_num, Or.inr (Or.inr rfl)⟩

-- A diagonal move whose length `6 = b₁` is a companion term of `K^1`.
example : ¬∀ x ∉ wythoffTerminalPSet 1, ∃ y ∈ wythoffTerminalPSet 1,
    wythoffTerminalMove 1 x y ∧ ¬(y.1 + 6 = x.1 ∧ y.2 + 6 = x.2) :=
  not_absorbing_without 1 le_rfl (by norm_num) (6, 6) ⟨6, by norm_num, Or.inr (Or.inr rfl)⟩

-- A diagonal move of length `21 = b₆` in `K^2`, where no pair `(aₙ, bₙ)` with `n < 5` can be
-- translated by `(21, 21)`.
example : ¬∀ x ∉ wythoffTerminalPSet 2, ∃ y ∈ wythoffTerminalPSet 2,
    wythoffTerminalMove 2 x y ∧ ¬(y.1 + 21 = x.1 ∧ y.2 + 21 = x.2) :=
  not_absorbing_without 2 (by norm_num) (by norm_num) (21, 21)
    ⟨21, by norm_num, Or.inr (Or.inr rfl)⟩

end MathlibExtTest.Combinatorics.WythoffTerminalPositionsWythoffTerminalNoRedundantMove
