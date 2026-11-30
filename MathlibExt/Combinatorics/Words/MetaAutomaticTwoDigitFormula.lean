/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.Words.MetaAutomaticTwo
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitMask

/-!
# The base-four digit formula for the second meta-automatic sequence

For every natural number, the value of the second meta-automatic sequence is the parity of
selected bits of its base-four digits. The binary mask theorem gives the masked digits; counting
ones in each pair of binary digits gives the unweighted digit sum, even when the mask leaves
leading zeros or yields zero.

## References

* John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of Integer
  Sequences 29 (2026), Article 26.4.1, pp. 1–23, Theorems 25 and 26, pp. 14–15.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Cloitre/cloitre20.pdf
-/

namespace MetaMathlibExt

-- Appending a base-four digit appends its two bits, except for insignificant high zeros.
private theorem count_ones_add_four_mul (d m : ℕ) (hd : d < 4) :
    (Nat.digits 2 (d + 4 * m)).count 1 = d % 2 + d / 2 + (Nat.digits 2 m).count 1 := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  by_cases hm : m = 0
  · subst m
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  rw [show d + 4 * m = d % 2 + 2 * (d / 2 + 2 * m) by omega,
    Nat.digits_add 2 (by decide) _ _ (by omega) (Or.inr (by omega)),
    Nat.digits_add 2 (by decide) _ _ (by omega) (Or.inr hm)]
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [Nat.add_comm]
  omega

-- Peel off the least significant digit of a finite, possibly padded, expansion.
private theorem count_ones_quaternary_sum (d : ℕ → ℕ) (l : ℕ) (hd : ∀ k < l, d k < 4) :
    (Nat.digits 2 (∑ k ∈ Finset.range l, d k * 4 ^ k)).count 1 =
      ∑ k ∈ Finset.range l, (d k % 2 + d k / 2) := by
  induction l generalizing d with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ' (fun k => d k * 4 ^ k) l,
      Finset.sum_range_succ' (fun k => d k % 2 + d k / 2) l]
    simp only [pow_succ, pow_zero, mul_one, ← Nat.mul_assoc, ← Finset.sum_mul]
    rw [Nat.add_comm, Nat.mul_comm _ 4, count_ones_add_four_mul _ _ (hd 0 (Nat.succ_pos _)),
      ih (fun k => d (k + 1)) (fun k hk => hd (k + 1) (Nat.succ_lt_succ hk))]
    exact Nat.add_comm _ _

/-- **Digit formula for $\mathcal{M}_2$.** For a natural number $n$ and $k \ge 0$, let
$d_k = \lfloor n / 4^k \rfloor \bmod 4$ be the $k$-th base-$4$ digit of $n$, and write
$d_k = 2 j_k + i_k$ with $i_k, j_k \in \{0, 1\}$. Let $c_k = i_k + j_k$ if $k \equiv 0 \pmod 3$,
$c_k = j_k$ if $k \equiv 1 \pmod 3$, and $c_k = i_k$ if $k \equiv 2 \pmod 3$. Then the
meta-automatic sequence $\mathcal{M}_2$, read as taking values in $\{0, 1\}$, satisfies
$\mathcal{M}_2(n) = (c_0 + c_1 + \cdots + c_n) \bmod 2$.

The digits $d_k$ with $k > n$ vanish, so the sum runs over all base-$4$ digits of $n$.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 25 (`jis-2026-26.4.1-thm-25`). -/
public theorem metaAutomaticTwo_digit_formula (n : ℕ) :
    metaAutomaticTwo n = decide ((∑ k ∈ Finset.range (n + 1),
      (if k % 3 = 0 then n / 4 ^ k % 4 % 2 + n / 4 ^ k % 4 / 2
        else if k % 3 = 1 then n / 4 ^ k % 4 / 2 else n / 4 ^ k % 4 % 2)) % 2 = 1) := by
  let q (m : ℕ) := ∑ i ∈ (Finset.range (m + 1)).filter (fun i => i % 3 ≠ 2),
    m / 2 ^ i % 2 * 2 ^ i
  obtain ⟨hM, hq⟩ := metaAutomaticTwo_eq_thueMorse_mask q (fun _ => rfl) n
  let d (k : ℕ) := if k % 3 = 0 then n / 4 ^ k % 4
    else if k % 3 = 1 then 2 * (n / 4 ^ k % 4 / 2) else n / 4 ^ k % 4 % 2
  have hd (k : ℕ) : d k < 4 := by
    dsimp [d]
    split <;> first | omega | split <;> omega
  rw [hM, thueMorse, hq, count_ones_quaternary_sum d (n + 1) (fun k _ => hd k)]
  congr 3
  apply Finset.sum_congr rfl
  intro k _
  dsimp [d]
  split
  · rfl
  · split <;> omega

end MetaMathlibExt
