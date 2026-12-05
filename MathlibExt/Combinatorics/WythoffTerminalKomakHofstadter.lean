/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
public import MathlibExt.NumberTheory.GeneralizedHofstadterGoldenRatio

/-!
# Hofstadter recursion for the Komak sequence

The Komak sequence `g = komakG` sets `g(n) = 1 - g(m)` for the least `m < n` with
`⌊nφ⌋ = ⌊mφ²⌋ + 1`, if there is one, and `g(n) = 1` otherwise. For `n ≥ 2` a natural number `m`
satisfies `⌊nφ⌋ = ⌊mφ²⌋ + 1` exactly when `m ≥ 1` and `n - 1 = ⌊mφ⌋`; then `m < n` and
`m = G(n - 1)`, where `G = hofstadterF 2` is Hofstadter's G-sequence. Since `G(N)` counts the
lower Wythoff numbers up to `N` (`floor_mul_goldenRatio_le_iff`), `n - 1` is one exactly when
`G(n - 2) < G(n - 1)`. This gives the recursion `komakG_hofstadter` of the Komak sequence
through `G`.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking
  Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6, Definition 1 and
  Proposition 4.
* The lower Wythoff numbers enter through `floor_mul_goldenRatio_le_iff` and
  `floor_floor_mul_goldenRatio_mul_goldenRatio` from
  `MathlibExt.NumberTheory.GeneralizedHofstadterGoldenRatio`.
-/

open scoped goldenRatio

namespace MetaMathlibExt

-- The lower Wythoff sequence `k ↦ ⌊kφ⌋` satisfies `k ≤ ⌊kφ⌋` and is strictly increasing.
private theorem le_floor_mul_goldenRatio (k : ℕ) : k ≤ ⌊(k : ℝ) * φ⌋₊ :=
  Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg k) Real.one_lt_goldenRatio.le)

private theorem strictMono_floor_mul_goldenRatio : StrictMono fun k : ℕ => ⌊(k : ℝ) * φ⌋₊ := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h : (k : ℝ) * φ + 1 ≤ ((k + 1 : ℕ) : ℝ) * φ := by
    push_cast
    nlinarith [Real.one_lt_goldenRatio]
  calc ⌊(k : ℝ) * φ⌋₊ < ⌊(k : ℝ) * φ⌋₊ + 1 := Nat.lt_succ_self _
    _ = ⌊(k : ℝ) * φ + 1⌋₊ := (Nat.floor_add_one (by positivity)).symm
    _ ≤ ⌊((k + 1 : ℕ) : ℝ) * φ⌋₊ := Nat.floor_mono h

-- For `n ≥ 2`, a solution `m` of `⌊nφ⌋ = ⌊mφ²⌋ + 1` is `G(n - 1)`, and then `G(n - 2) < G(n - 1)`.
private theorem eq_hofstadterF_of_floor_eq {n m : ℕ} (hn : 2 ≤ n)
    (h : ⌊(n : ℝ) * φ⌋₊ = ⌊(m : ℝ) * φ ^ 2⌋₊ + 1) :
    m = hofstadterF 2 (n - 1) ∧ hofstadterF 2 (n - 2) < hofstadterF 2 (n - 1) := by
  have hmono := strictMono_floor_mul_goldenRatio
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := le_floor_mul_goldenRatio n
      simp only [Nat.cast_zero, zero_mul, Nat.floor_zero, zero_add] at h
      omega
    · exact hm
  -- `⌊nφ⌋ = ⌊(⌊mφ⌋ + 1)φ⌋`, so `n = ⌊mφ⌋ + 1`.
  have hnq : n = ⌊(m : ℝ) * φ⌋₊ + 1 := by
    refine hmono.injective ?_
    simp only [Nat.cast_add_one]
    rw [h, (floor_floor_mul_goldenRatio_mul_goldenRatio hm).2]
  have hle : m ≤ hofstadterF 2 (n - 1) := (floor_mul_goldenRatio_le_iff m (n - 1)).1 (by omega)
  refine ⟨le_antisymm hle ?_, ?_⟩
  · by_contra hlt
    have h1 := (floor_mul_goldenRatio_le_iff _ (n - 1)).2 le_rfl
    have h2 := hmono (show m < hofstadterF 2 (n - 1) by omega)
    simp only at h2
    omega
  · by_contra hge
    have h1 := (floor_mul_goldenRatio_le_iff m (n - 2)).2 (by omega)
    omega

-- For `n ≥ 2`, if `G(n - 2) < G(n - 1)`, then `m = G(n - 1)` satisfies `m < n` and
-- `⌊nφ⌋ = ⌊mφ²⌋ + 1`.
private theorem floor_eq_of_hofstadterF_lt {n : ℕ} (hn : 2 ≤ n)
    (h : hofstadterF 2 (n - 2) < hofstadterF 2 (n - 1)) :
    hofstadterF 2 (n - 1) < n ∧
      ⌊(n : ℝ) * φ⌋₊ = ⌊((hofstadterF 2 (n - 1) : ℕ) : ℝ) * φ ^ 2⌋₊ + 1 := by
  set j := hofstadterF 2 (n - 1) with hj
  have hj1 : 1 ≤ j := by omega
  have ha1 : ⌊(j : ℝ) * φ⌋₊ ≤ n - 1 := (floor_mul_goldenRatio_le_iff j (n - 1)).2 le_rfl
  have ha2 : ¬ ⌊(j : ℝ) * φ⌋₊ ≤ n - 2 := fun h' => by
    have := (floor_mul_goldenRatio_le_iff j (n - 2)).1 h'
    omega
  have ha : ⌊(j : ℝ) * φ⌋₊ + 1 = n := by omega
  refine ⟨by have := le_floor_mul_goldenRatio j; omega, ?_⟩
  rw [← (floor_floor_mul_goldenRatio_mul_goldenRatio hj1).2, ← Nat.cast_add_one, ha]

/-- **Hofstadter recursion for the Komak sequence.** Let $h$ be Hofstadter's $G$-sequence
(OEIS A005206), given by $h(0) = 0$ and $h(n) = n - h(h(n - 1))$ for $n \ge 1$. The sequence
$g$ of Komak et al. satisfies $g(0) = 1$, $g(1) = 0$, and for every $n \ge 2$,
$g(n) = 1 - g(h(n - 1))$ if $h(n - 2) < h(n - 1)$, and $g(n) = 1$ otherwise.

The source prints $g(1) = 1$. With $\varphi$ the golden ratio, $\lfloor \varphi \rfloor = 1 =
\lfloor 0 \cdot \varphi^2 \rfloor + 1$, so the definition of $g$ gives $g(1) = 1 - g(0) = 0$,
as in the source's table of values; the value is corrected to $g(1) = 0$.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Proposition 4 (`jis-2026-26.1.6-prop-4`). -/
public theorem komakG_hofstadter :
    komakG 0 = 1 ∧ komakG 1 = 0 ∧ ∀ n, 2 ≤ n →
      komakG n = if hofstadterF 2 (n - 2) < hofstadterF 2 (n - 1) then
        1 - komakG (hofstadterF 2 (n - 1)) else 1 := by
  refine ⟨komakG_zero, komakG_one, fun n hn => ?_⟩
  rw [komakG]
  split_ifs with h hc hc
  · rw [(eq_hofstadterF_of_floor_eq hn (Nat.find_spec h).2).1]
  · exact absurd (eq_hofstadterF_of_floor_eq hn (Nat.find_spec h).2).2 hc
  · obtain ⟨hlt, heq⟩ := floor_eq_of_hofstadterF_lt hn hc
    exact absurd ⟨_, hlt, heq⟩ h
  · rfl

end MetaMathlibExt
