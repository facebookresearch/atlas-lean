/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fibternary multiples

Every positive integer has a positive multiple whose base-$3$ digits are all $0$ or $1$, with no
two adjacent digits equal to $1$.

## Main results

- `MetaMathlibExt.exists_fibternary_multiple`: every positive integer has a Fibternary multiple.

## Implementation notes

The numbers $a_k = 1 + 9 + \cdots + 9^{k-1}$ have base-$3$ digits $1, 0, 1, \ldots, 0, 1$. For
$n \ge 1$, two of $a_0, \ldots, a_n$ leave the same remainder modulo $n$, say $a_i$ and $a_j$ with
$i < j$. Their difference $9^i a_{j-i}$ is a multiple of $n$, and its base-$3$ digits are $2i$
zeros followed by the digits of $a_{j-i}$.

## References

- [E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to Tribonacci
  Numbers* (Proposition 22, p. 30)][chen2025tribonacci]
-/

namespace MetaMathlibExt

-- The sum `1 + 9 + ⋯ + 9 ^ (k - 1)`.
private def nineRepunit (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, 9 ^ t

private theorem nineRepunit_succ (k : ℕ) : nineRepunit (k + 1) = 1 + 3 * (3 * nineRepunit k) := by
  have h : nineRepunit (k + 1) = 9 * nineRepunit k + 1 := geom_sum_succ
  omega

private theorem nineRepunit_add (i d : ℕ) :
    nineRepunit (i + d) = nineRepunit i + 9 ^ i * nineRepunit d := by
  unfold nineRepunit
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

-- The base-`3` digits of `1 + 9 + ⋯ + 9 ^ k` are `1, 0, 1, …, 0, 1`: all at most `1`, with no two
-- adjacent `1`s.
private theorem digits_nineRepunit (k : ℕ) :
    (∀ e ∈ Nat.digits 3 (nineRepunit (k + 1)), e ≤ 1) ∧
      ¬ [1, 1] <:+: Nat.digits 3 (nineRepunit (k + 1)) := by
  induction k with
  | zero =>
    have h : nineRepunit 1 = 1 := by simp [nineRepunit]
    rw [h]
    refine ⟨by simp, ?_⟩
    rw [Nat.digits_of_lt 3 1 one_ne_zero (by norm_num)]
    intro h
    have := h.length_le
    simp at this
  | succ k ih =>
    have hpos : 0 < nineRepunit (k + 1) := by rw [nineRepunit_succ]; omega
    have h : Nat.digits 3 (nineRepunit (k + 1 + 1)) =
        1 :: 0 :: Nat.digits 3 (nineRepunit (k + 1)) := by
      rw [nineRepunit_succ, Nat.digits_add 3 (by norm_num) 1 _ (by norm_num) (Or.inl one_ne_zero),
        show 3 * nineRepunit (k + 1) = 0 + 3 * nineRepunit (k + 1) by rw [zero_add],
        Nat.digits_add 3 (by norm_num) 0 _ (by norm_num) (Or.inr hpos.ne')]
    rw [h]
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact le_rfl
      rcases List.mem_cons.1 he with rfl | he
      · exact zero_le_one
      exact ih.1 e he
    · rw [List.infix_cons_iff, List.infix_cons_iff]
      rintro (hp | hp | hi)
      · simp at hp
      · simp at hp
      · exact ih.2 hi

-- Leading zeros, which are the low base-`3` digits of a multiple of a power of `9`, create no two
-- adjacent `1`s.
private theorem not_infix_replicate_zero_append {l : List ℕ} (h : ¬ [1, 1] <:+: l) (r : ℕ) :
    ¬ [1, 1] <:+: List.replicate r 0 ++ l := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, List.infix_cons_iff]
    rintro (hp | hi)
    · simp at hp
    · exact ih hi

/-- **Fibternary multiples.** Every positive integer $n$ has a positive multiple $m$ that is
Fibternary: the base-$3$ digits of $m$ are all $0$ or $1$, and no two consecutive digits
of $m$ are both $1$.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 22 (`jis-2025-25.5.4-prop-22`). -/
public theorem exists_fibternary_multiple (n : ℕ) (hn : 0 < n) :
    ∃ m, 0 < m ∧ n ∣ m ∧ (∀ e ∈ Nat.digits 3 m, e ≤ 1) ∧ ¬ [1, 1] <:+: Nat.digits 3 m := by
  -- Two of the `n + 1` numbers `nineRepunit 0, …, nineRepunit n` agree modulo `n`.
  obtain ⟨x, -, y, -, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 1)) (t := Finset.range n) (f := fun k => nineRepunit k % n)
    (by simp) (fun k _ => Finset.mem_range.2 (Nat.mod_lt _ hn))
  wlog hlt : x < y generalizing x y
  · exact this y x hxy.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  obtain ⟨d, rfl⟩ : ∃ d, y = x + (d + 1) := ⟨y - x - 1, by omega⟩
  have hpos : 0 < nineRepunit (d + 1) := by rw [nineRepunit_succ]; omega
  have hdigits : Nat.digits 3 (9 ^ x * nineRepunit (d + 1)) =
      List.replicate (2 * x) 0 ++ Nat.digits 3 (nineRepunit (d + 1)) := by
    rw [show (9 : ℕ) ^ x = 3 ^ (2 * x) by rw [pow_mul]; norm_num,
      Nat.digits_base_pow_mul (by norm_num) hpos]
  refine ⟨9 ^ x * nineRepunit (d + 1), by positivity, ?_, ?_, ?_⟩
  · have hmod : (nineRepunit (x + (d + 1)) - nineRepunit x) % n = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq heq.symm
    rw [nineRepunit_add, Nat.add_sub_cancel_left] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  · rw [hdigits]
    intro e he
    rcases List.mem_append.1 he with he | he
    · rw [List.eq_of_mem_replicate he]
      exact zero_le_one
    · exact (digits_nineRepunit d).1 e he
  · rw [hdigits]
    exact not_infix_replicate_zero_append (digits_nineRepunit d).2 _

end MetaMathlibExt
