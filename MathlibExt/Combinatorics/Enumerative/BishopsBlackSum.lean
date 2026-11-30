/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Closed form for nonattacking bishops on black squares

For every natural board size $m$ and number of pieces $k$, the count on the black squares
of the $m \times m$ board is a binomial-weighted sum of extended Stirling numbers.
We index the sum by subsets of the $\lfloor m/2 \rfloor$ available indices. When the board
size increases, splitting subsets according to whether they contain the new index accounts
for Pascal's identity; the Stirling recurrence accounts for the rest of the board recurrence.

## References

* Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
  Journal of Integer Sequences 28 (2025), Article 25.8.6, pp. 5–6, Theorem 4, equations (2) and (4).
* Donald E. Knuth, *Two Notes on Notation*, American Mathematical Monthly 99 (1992),
  pp. 403–422, the section on Stirling numbers (integer-argument convention).
* `MathlibExt.Combinatorics.Enumerative.NonattackingBishopsAnassas` supplies
  `bishopsBlack_recurrence`; its proof of `bishopsSquare_eq_sum` also uses the Stirling and
  Pascal recurrences, with a binomial-weighted rather than subset-indexed sum.
-/

namespace MetaMathlibExt

open Finset

-- The integer parameter is the deficiency: board size minus number of pieces.
private def blackStirlingSum (m : ℕ) (d : ℤ) : ℤ :=
  ∑ s ∈ (range (m / 2)).powerset, (extStirlingSecond ((m : ℤ) - s.card) d : ℤ)

private theorem blackStirlingSum_step (m : ℕ) (d : ℤ) :
    blackStirlingSum (m + 1) d =
      blackStirlingSum m (d - 1) + (d + (m % 2 : ℕ)) * blackStirlingSum m d := by
  have hstep :
      (∑ s ∈ (range (m / 2)).powerset, (extStirlingSecond ((m + 1 : ℕ) - (s.card : ℤ)) d : ℤ)) =
        blackStirlingSum m (d - 1) + d * blackStirlingSum m d := by
    rw [blackStirlingSum, blackStirlingSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hs' : s.card ≤ m / 2 := by simpa using card_le_card (mem_powerset.mp hs)
    let n := m - s.card
    have hn : (m : ℤ) - s.card = (n : ℤ) := by dsimp [n]; omega
    have hn' : ((m + 1 : ℕ) : ℤ) - s.card = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hn, hn']
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · simp [extStirlingSecond, show ¬ 0 ≤ d by omega, show ¬ 1 ≤ d by omega]
    · simp [extStirlingSecond, Nat.stirlingSecond_succ_zero]
    · lift d to ℕ using hd.le
      rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega,
        extStirlingSecond_natCast, extStirlingSecond_natCast, extStirlingSecond_natCast,
        Nat.stirlingSecond_succ_left n d (by omega)]
      simp [Nat.cast_add, Nat.cast_mul, add_comm]
  have hhalf : (m + 1) / 2 = m / 2 + m % 2 := by omega
  rcases show m % 2 = 0 ∨ m % 2 = 1 by omega with h | h
  · simpa only [blackStirlingSum, hhalf, h, add_zero, Nat.cast_zero] using hstep
  · have hinsert :
        blackStirlingSum (m + 1) d =
          (∑ s ∈ (range (m / 2)).powerset,
            (extStirlingSecond ((m + 1 : ℕ) - (s.card : ℤ)) d : ℤ)) + blackStirlingSum m d := by
      rw [blackStirlingSum, hhalf, h, range_add_one, sum_powerset_insert notMem_range_self]
      congr 1
      unfold blackStirlingSum
      refine sum_congr rfl fun s hs => ?_
      have hnot : m / 2 ∉ s := fun hm => notMem_range_self (mem_powerset.mp hs hm)
      rw [card_insert_of_notMem hnot]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    rw [hinsert, hstep, h, Nat.cast_one, add_mul, one_mul, add_assoc]

private theorem bishopsBlack_eq_blackStirlingSum (m k : ℕ) :
    (bishopsBlack m k : ℤ) = blackStirlingSum m ((m : ℤ) - k) := by
  have hzero (m : ℕ) : (bishopsBlack m 0 : ℤ) = blackStirlingSum m m := by
    rw [(bishopsBlack_recurrence m 0).2.1, blackStirlingSum, sum_eq_single ∅]
    · simp [extStirlingSecond_natCast, Nat.stirlingSecond_self]
    · intro s hs hne
      have hs' : s.card ≤ m / 2 := by simpa using card_le_card (mem_powerset.mp hs)
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      rw [show (m : ℤ) - s.card = ((m - s.card : ℕ) : ℤ) by omega,
        extStirlingSecond_natCast, Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero]
    · simp
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simpa using hzero 0
    | succ k =>
      rw [(bishopsBlack_recurrence 0 k).2.2]
      simp [blackStirlingSum, extStirlingSecond, show ¬ (k : ℤ) ≤ -1 by omega]
  | succ m ih =>
    cases k with
    | zero => simpa using hzero (m + 1)
    | succ k =>
      rw [(bishopsBlack_recurrence m k).1, ih k, ih (k + 1), blackStirlingSum_step]
      rw [show ((m + 1 : ℕ) : ℤ) - (k + 1 : ℕ) = (m : ℤ) - k by omega,
        show (m : ℤ) - (k + 1 : ℕ) = (m : ℤ) - k - 1 by omega,
        show ((m : ℤ) - k + 1 - ((m + 1) % 2 : ℕ)) = (m : ℤ) - k + (m % 2 : ℕ) by omega]

/-- **Sum formula for bishops on the black squares.** Let $R_K(m, k)$ be the number of
nonattacking placements of $k$ bishops on the black squares $(i, j)$, with $i + j$ odd, of the
board $\{1, \dots, m\}^2$, and let ${n \brace j}$ be Knuth's extended Stirling numbers of the
second kind. For all natural numbers $m$ and $k$,
$$R_K(m, k) = \sum_{j=0}^{k} \binom{\lfloor m/2 \rfloor}{j} {m-j \brace m-k}.$$

Source: Eder G. Santos, *Counting Nonattacking Chess Piece Placements: Bishops and Anassas*,
Journal of Integer Sequences 28 (2025), Article 25.8.6, Theorem 4 (`jis-2025-25.8.6-thm-4`). -/
public theorem bishopsBlack_eq_sum (m k : ℕ) :
    bishopsBlack m k =
      ∑ j ∈ range (k + 1), (m / 2).choose j * extStirlingSecond ((m : ℤ) - j) ((m : ℤ) - k) := by
  have hsum := bishopsBlack_eq_blackStirlingSum m k
  rw [blackStirlingSum,
    sum_powerset_apply_card (fun j => (extStirlingSecond ((m : ℤ) - j) ((m : ℤ) - k) : ℤ)),
    card_range] at hsum
  simp only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum] at hsum
  rw [Int.ofNat_inj.mp hsum]
  -- Both sums can be restricted to the smaller range: the other terms vanish.
  trans ∑ j ∈ range (min (m / 2) k + 1),
    (m / 2).choose j * extStirlingSecond ((m : ℤ) - j) ((m : ℤ) - k)
  · symm
    refine sum_subset (range_mono (by omega)) fun j hj hmin => ?_
    simp only [mem_range] at hj hmin
    have hjk : k < j := by omega
    have hjm : j ≤ m := by omega
    have hkm : k ≤ m := by omega
    rw [← Nat.cast_sub hjm, ← Nat.cast_sub hkm, extStirlingSecond_natCast,
      Nat.stirlingSecond_eq_zero_of_lt (by omega), mul_zero]
  · refine sum_subset (range_mono (by omega)) fun j hj hmin => ?_
    simp only [mem_range] at hj hmin
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]

end MetaMathlibExt
