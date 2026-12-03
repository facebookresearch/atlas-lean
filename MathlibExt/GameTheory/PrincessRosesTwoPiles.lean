/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessAndRosesSimplification
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two-pile Princess and the Roses

For two labelled piles, encode the parity table by two bits: the low bit is the parity of the
sum, and the high bit is the parity of the smaller pile. This encoding does not depend on the
order of the labels, even when a move from two equal piles reverses their order.

## Reference

Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
Article G4, Sections 2.1–2.3, Theorem 8.
-/

namespace MetaMathlibExt

open SpragueGrundy

private def pileValue (a b : ℕ) : ℕ := 2 * (min a b % 2) + (a + b) % 2

private theorem two_pile_move {p q : Fin 2 → ℕ} :
    q ∈ (princessRoses p).moves p ↔
      (q 0 ≤ p 0 ∧ p 0 ≤ q 0 + 1) ∧ (q 1 ≤ p 1 ∧ p 1 ≤ q 1 + 1) ∧
      q 0 + q 1 < p 0 + p 1 := by
  rw [mem_princessRoses_moves_iff]
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ]
  omega

-- A single decrement changes the parity of the sum. A double decrement changes the
-- parity of the minimum. This argument also covers a change of order between tied piles.
private theorem pileValue_ne_of_move {p q : Fin 2 → ℕ} (h : q ∈ (princessRoses p).moves p) :
    pileValue (q 0) (q 1) ≠ pileValue (p 0) (p 1) := by
  obtain ⟨h₀, h₁, hsum⟩ := two_pile_move.mp h
  unfold pileValue
  omega

-- To lower the low bit alone, take from the larger pile. To lower the high bit,
-- take from a smallest pile, and also from the other pile if the low bit must be retained.
private theorem lower_pileValue {a b m : ℕ} (hm : m < pileValue a b) :
    (0 < a ∧ pileValue (a - 1) b = m) ∨ (0 < b ∧ pileValue a (b - 1) = m) ∨
      (0 < a ∧ 0 < b ∧ pileValue (a - 1) (b - 1) = m) := by
  unfold pileValue at *
  omega

private theorem exists_move_of_lt_pileValue (p : Fin 2 → ℕ) {m : ℕ}
    (hm : m < pileValue (p 0) (p 1)) :
    ∃ q ∈ (princessRoses p).moves p, pileValue (q 0) (q 1) = m := by
  rcases lower_pileValue hm with ⟨ha, hv⟩ | ⟨hb, hv⟩ | ⟨ha, hb, hv⟩
  · refine ⟨![p 0 - 1, p 1], two_pile_move.mpr ?_, hv⟩
    simp
    omega
  · refine ⟨![p 0, p 1 - 1], two_pile_move.mpr ?_, hv⟩
    simp
    omega
  · refine ⟨![p 0 - 1, p 1 - 1], two_pile_move.mpr ?_, hv⟩
    simp
    omega

-- The public mex rule applies to an actual Nim representative. Compare its exclusion
-- and lower-option witnesses with the two arithmetic facts above to determine its size.
private theorem size_eq_pileValue (p : Fin 2 → ℕ) (n : ℕ)
    (hn : Equiv (princessRoses p) (nimHeap n)) : n = pileValue (p 0) (p 1) := by
  obtain ⟨hexclude, hreach⟩ := spragueGrundyValue_eq_mex_options _ _ hn
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q, hq, heq⟩ := hreach _ hlt
    exact pileValue_ne_of_move hq (size_eq_pileValue q _ heq).symm
  · by_contra! hlt
    obtain ⟨q, hq, hv⟩ := exists_move_of_lt_pileValue p hlt
    obtain ⟨k, hk⟩ := sprague_grundy (princessRoses q)
    exact hexclude q hq ((size_eq_pileValue q k hk).trans hv ▸ hk)
termination_by p 0 + p 1
decreasing_by all_goals exact (two_pile_move.mp hq).2.2

/-- **Sprague–Grundy values of two-pile Princess and the Roses.** For natural numbers $a \ge b$,
the Princess and the Roses position $(a, b)$ is equivalent to the Nim heap $*n$, that is, it has
Sprague–Grundy value $n$, where $n = 0$ if $a$ and $b$ are both even, $n = 1$ if $a$ is odd and
$b$ is even, $n = 2$ if $a$ and $b$ are both odd, and $n = 3$ if $a$ is even and $b$ is odd.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 8 (`integers-2026-G4-thm-8`). -/
public theorem princessRoses_two_piles_equiv_nimHeap (a b : ℕ) (hab : b ≤ a) :
    Equiv (princessRoses ![a, b])
      (nimHeap (if Even a then (if Even b then 0 else 3) else (if Even b then 1 else 2))) := by
  obtain ⟨n, hn⟩ := sprague_grundy (princessRoses ![a, b])
  have hv : n = pileValue a b := size_eq_pileValue ![a, b] n hn
  simp only [pileValue, min_eq_right hab] at hv
  convert hn using 2
  simp only [Nat.even_iff]
  split_ifs <;> omega

end MetaMathlibExt
