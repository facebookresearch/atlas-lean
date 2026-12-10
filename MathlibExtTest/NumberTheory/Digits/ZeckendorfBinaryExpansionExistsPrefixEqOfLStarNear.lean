/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear

/-!
# Tests for nearby expansions sharing long prefixes

Corollaries of `MetaMathlibExt.exists_prefix_eq_of_lStar_near` for each case of
$\inf(\varepsilon)$: with infinite support, the expansions on both sides of
$x = \sum_k \varepsilon_k Q_k$ agree with $\varepsilon$ on any prescribed prefix; with last nonzero
digit $c$, the expansions just below $x$ lower the digit at $c$ by one and continue with the
maximal block, so they differ at $c$ from the expansions just above $x$.
-/

namespace MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear

open MetaMathlibExt

/-- With infinite support, every other expansion with value close to `x`, on either side,
agrees with `ε` at the indices `i ≤ n`. -/
theorem prefix_eq_of_infinite_support (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ} (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L)
    (hinf : ∀ c, ∃ i, c < i ∧ ε i ≠ 0) (n : ℕ) :
    ∃ δ > 0, ∀ ε' ∈ lStarCollection L, ε' ≠ ε →
      |∑' k, (ε' k : ℝ) * Q k - ∑' k, (ε k : ℝ) * Q k| < δ → ∀ i ≤ n, ε' i = ε i := by
  obtain ⟨δ, hδ, habove, hbelow⟩ := exists_prefix_eq_of_lStar_near L hL he hQ hQ01 hbij hε n
  refine ⟨δ, hδ, fun ε' hε' hne hclose i hi => ?_⟩
  rw [abs_lt] at hclose
  rcases lt_trichotomy (∑' k, (ε' k : ℝ) * Q k) (∑' k, (ε k : ℝ) * Q k) with hlt | heq | hgt
  · rw [hbelow ε' hε' (by linarith) hlt i hi, lStarInf_of_infinite_support L hinf]
  · exact absurd (hbij.injOn hε' hε heq) hne
  · exact habove ε' hε' hgt (by linarith) i hi

/-- With last nonzero digit `c`, the expansions just below `x` agree with `ε` before `c`, have
digit `ε c - 1` at `c`, and agree with the maximal block starting at `c + 1` up to index
`c + 1 + m`. -/
theorem digits_below_of_last_nonzero (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ} (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L) {c : ℕ} (hc : ε c ≠ 0)
    (hzero : ∀ i, c < i → ε i = 0) (m : ℕ) :
    ∃ δ > 0, ∀ ε' ∈ lStarCollection L,
      ∑' k, (ε k : ℝ) * Q k - δ < ∑' k, (ε' k : ℝ) * Q k →
      ∑' k, (ε' k : ℝ) * Q k < ∑' k, (ε k : ℝ) * Q k →
        (∀ i < c, ε' i = ε i) ∧ ε' c = ε c - 1 ∧
          ∀ j ≤ m, ε' (c + 1 + j) = L.getD (j % L.length) 0 := by
  obtain ⟨δ, hδ, -, hbelow⟩ :=
    exists_prefix_eq_of_lStar_near L hL he hQ hQ01 hbij hε (c + 1 + m)
  obtain ⟨hbefore, hat, hafter⟩ := lStarInf_of_last_nonzero L hc hzero
  refine ⟨δ, hδ, fun ε' hε' h1 h2 => ⟨fun i hi => ?_, ?_, fun j hj => ?_⟩⟩
  · rw [hbelow ε' hε' h1 h2 i (by omega), hbefore i hi]
  · rw [hbelow ε' hε' h1 h2 c (by omega), hat]
  · rw [hbelow ε' hε' h1 h2 _ (by omega), hafter _ (by omega),
      maxLStarBlock_of_le (by omega), show c + 1 + j - (c + 1) = j by omega]

/-- With last nonzero digit `c`, an expansion just above `x` and an expansion just below `x`
differ by exactly one at index `c`. -/
theorem digit_jump_of_last_nonzero (L : List ℕ) (hL : 2 ≤ L.length)
    (he : L.getD 0 0 ≠ 0) {Q : ℕ → ℝ} (hQ : StrictAnti Q) (hQ01 : ∀ n, 0 < Q n ∧ Q n < 1)
    (hbij : Set.BijOn (fun ε : ℕ → ℕ => ∑' k, (ε k : ℝ) * Q k) (lStarCollection L)
      (Set.Ioo 0 1)) {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L) {c : ℕ} (hc : ε c ≠ 0)
    (hzero : ∀ i, c < i → ε i = 0) :
    ∃ δ > 0, ∀ ε' ∈ lStarCollection L, ∀ ε'' ∈ lStarCollection L,
      ∑' k, (ε k : ℝ) * Q k < ∑' k, (ε' k : ℝ) * Q k →
      ∑' k, (ε' k : ℝ) * Q k < ∑' k, (ε k : ℝ) * Q k + δ →
      ∑' k, (ε k : ℝ) * Q k - δ < ∑' k, (ε'' k : ℝ) * Q k →
      ∑' k, (ε'' k : ℝ) * Q k < ∑' k, (ε k : ℝ) * Q k → ε'' c + 1 = ε' c := by
  obtain ⟨δ, hδ, habove, hbelow⟩ := exists_prefix_eq_of_lStar_near L hL he hQ hQ01 hbij hε c
  refine ⟨δ, hδ, fun ε' hε' ε'' hε'' h1 h2 h3 h4 => ?_⟩
  rw [habove ε' hε' h1 h2 c le_rfl, hbelow ε'' hε'' h3 h4 c le_rfl,
    (lStarInf_of_last_nonzero L hc hzero).2.1]
  omega

end MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionExistsPrefixEqOfLStarNear
