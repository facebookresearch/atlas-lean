/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalKomakHofstadter
import MathlibExt.Combinatorics.WythoffTerminalKomakPPositions

/-! Komak's pair at `n = 4`, and a classical Wythoff P-position that is no P-position of `K²`. -/

open scoped goldenRatio

namespace MetaMathlibExt.WythoffTerminalKomakPPositionsTest

-- `⌊4φ⌋ = 6`, since `G(5) = 3 < 4 ≤ G(6) = 4` for Hofstadter's G-sequence `G`.
private theorem floor_four : ⌊((4 : ℕ) : ℝ) * φ⌋₊ = 6 := by
  have h6 := (floor_mul_goldenRatio_le_iff 4 6).2 (by decide)
  have h5 := (floor_mul_goldenRatio_le_iff 4 5).not.2 (by decide)
  omega

private theorem floor_four_sq : ⌊((4 : ℕ) : ℝ) * φ ^ 2⌋₊ = 10 := by
  rw [Real.goldenRatio_sq, mul_add, mul_one, Nat.floor_add_natCast (by positivity), floor_four]

-- `G(2) < G(3)`, so `g(4) = 1 - g(G(3)) = 1 - g(2) = 0`.
private theorem komakG_four : komakG 4 = 0 := by
  obtain ⟨-, h1, hrec⟩ := komakG_hofstadter
  have hG : hofstadterF 2 0 = 0 ∧ hofstadterF 2 1 = 1 ∧ hofstadterF 2 2 = 1 ∧
      hofstadterF 2 3 = 2 := by
    decide
  obtain ⟨g0, g1, g2, g3⟩ := hG
  have h2 : komakG 2 = 1 := by
    rw [hrec 2 le_rfl]
    simp [g0, g1, h1]
  rw [hrec 4 (by decide)]
  simp [g2, g3, h2]

-- At `n = 4`, `g(4) = 0` lowers the first coordinate: Komak's pair is `(5, 10)`, not the classical
-- Wythoff pair `(⌊4φ⌋, ⌊4φ²⌋) = (6, 10)`. Since the move from `(6, 10)` to `(5, 10)` stays in the
-- set when it starts there, `(6, 10)` lies outside it.
example :
    let S : Set (ℕ × ℕ) := {p | p.1 + p.2 ≤ 2} ∪ {p | ∃ n : ℕ,
      p = (⌊(n : ℝ) * Real.goldenRatio⌋₊ + komakG n - 1,
        ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ + komakG n) ∨
      p = (⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ + komakG n,
        ⌊(n : ℝ) * Real.goldenRatio⌋₊ + komakG n - 1)}
    (5, 10) ∈ S ∧ (6, 10) ∉ S := by
  intro S
  have h5 : (5, 10) ∈ S := by
    refine Or.inr ⟨4, Or.inl ?_⟩
    rw [floor_four, floor_four_sq, komakG_four]
  exact ⟨h5, fun h6 =>
    komak_pPositions.1 (6, 10) (5, 10) h6 ⟨by decide, Or.inl ⟨rfl, by decide⟩⟩ h5⟩

end MetaMathlibExt.WythoffTerminalKomakPPositionsTest
