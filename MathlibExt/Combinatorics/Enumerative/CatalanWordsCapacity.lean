/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Fib.Basic
-- Provides `Nat.instLattice`, through which the suprema in `wordCapacity` have always elaborated.
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaDist

/-!
# Capacity of Catalan words

The capacity of a word of natural numbers, viewed as a bargraph, is the number of cells of water
it holds. This file defines capacity, Catalan words, and the capacity distribution of the Catalan
words with a given last letter, following Mansour and Shattuck.

The two Fibonacci identities express even Fibonacci numbers and binomial sums of odd Fibonacci
numbers as double sums of binomially weighted odd Fibonacci numbers. The second one gives
`catalanCapacityDist_eval_zero`, the number of Catalan words of capacity zero with a given last
letter $i \ge 2$.

`catalanWords_capacity_natDegree` bounds the total water by counting the deficit from the
maximum column depth. A word with two rising ramps and a constant valley attains the bound.
`catalanWords_capacity_leadingCoeff` uses equality in the deficit bound to show that every
maximizer has this shape, then counts the maximizing depths.

For positive lengths, the staircase and the all-ones word give the singleton smooth-word
boundary distributions. At length at least two, appending a final $1$ preserves capacity and
identifies the smooth words ending in $1$ with shorter smooth words ending in $1$ or $2$.

## References

* Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to
  Capacity*, INTEGERS 25 (2025), Article A5, pp. 1–36, Sections 1–3 (capacity and the Catalan
  and smooth models), Theorem 2 and Corollary 4 (pp. 12–14), and Lemma 7 (boundary values, p. 19).
  <https://math.colgate.edu/~integers/z5/z5.pdf>
* The smooth boundary proof adapts `mem_catalanWords_succ_iff`, `snoc_mem_catalanWords`,
  and `dist_succ_succ_one` from the Catalan proof in this module.
-/

namespace MetaMathlibExt

open Finset

namespace fib_two_mul_eq_sum_sum_choose_mul_fib_odd

private theorem sum_pow_mul_fib (k : ℕ) :
    ∑ m ∈ range (k + 1), 2 ^ (k - m) * (if m = 0 then 1 else Nat.fib (2 * m - 1)) =
      Nat.fib (2 * k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    -- Every old term doubles, and the new term contributes the next odd Fibonacci number.
    have hpow (m : ℕ) (hm : m ∈ range (k + 1)) :
        2 ^ (k + 1 - m) = 2 * 2 ^ (k - m) := by
      rw [mem_range] at hm
      rw [show k + 1 - m = k - m + 1 by omega, pow_succ']
    rw [sum_congr rfl (fun m hm =>
      congrArg (· * (if m = 0 then 1 else Nat.fib (2 * m - 1))) (hpow m hm))]
    simp_rw [mul_assoc]
    rw [← mul_sum, ih]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.succ_ne_zero, ite_false]
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega,
      Nat.fib_add_two (n := 2 * k + 2), Nat.fib_add_two (n := 2 * k + 1),
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    omega

end fib_two_mul_eq_sum_sum_choose_mul_fib_odd

/-- **A double-sum identity for even-indexed Fibonacci numbers.** Let $F_k$ be the Fibonacci
numbers, with $F_0 = 0$, $F_1 = 1$ and $F_{k+2} = F_{k+1} + F_k$, and set $F_{-1} = 1$. For every
natural number $n \ge 1$,
$$F_{2n} = \sum_{j=1}^{n} \sum_{m=0}^{n-j} \binom{n-m-1}{j-1} F_{2m-1}.$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 5 (`integers-2025-A5-lem-5`). -/
public theorem fib_two_mul_eq_sum_sum_choose_mul_fib_odd (n : ℕ) (hn : 1 ≤ n) :
    Nat.fib (2 * n) =
      ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (n - j + 1),
        (n - m - 1).choose (j - 1) * (if m = 0 then 1 else Nat.fib (2 * m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  -- Fixing m first leaves the complete binomial row with upper index k - m.
  rw [sum_comm' (t' := range (k + 1)) (s' := fun m => Ico 1 (k - m + 2)) (fun j m => by
    simp only [mem_Icc, mem_range, mem_Ico]
    omega)]
  rw [show 2 * (k + 1) = 2 * k + 2 by omega,
    ← fib_two_mul_eq_sum_sum_choose_mul_fib_odd.sum_pow_mul_fib]
  apply sum_congr rfl
  intro m hm
  rw [← sum_mul, sum_Ico_eq_sum_range]
  simp only [mem_range] at hm
  rw [show k + 1 - m - 1 = k - m by omega]
  simp [Nat.sum_range_choose]

namespace sum_choose_mul_fib_odd_eq_choose_add_sum

private theorem fib_odd_split (m : ℕ) :
    Nat.fib (2 * m + 1) = (if m = 0 then 1 else Nat.fib (2 * m - 1)) +
      ∑ r ∈ range m, Nat.fib (2 * r + 1) := by
  have h (k : ℕ) : ∑ r ∈ range k, Nat.fib (2 * r + 1) = Nat.fib (2 * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.fib_add_two]
  rw [h]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega,
      Nat.fib_add_two, show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]

private theorem sum_rows (n i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n + 1) :
    (∑ m ∈ range (n + 1 - i), (n - m - 2).choose (i - 2) * Nat.fib (2 * m + 1)) =
      ∑ j ∈ Icc i n, ∑ m ∈ range (n - j + 1),
        (n - m - 2).choose (j - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1)) := by
  induction hd : n + 1 - i generalizing i with
  | zero =>
    simp [Icc_eq_empty_of_lt (show n < i by omega)]
  | succ d ih =>
    have hi' : i ≤ n := by omega
    rw [← insert_Icc_succ_left_eq_Icc hi', sum_insert (by simp), Nat.succ_eq_succ,
      ← ih (i + 1) (by omega) (by omega) (by omega)]
    have : d = n - i := by omega
    subst d
    -- Splitting each Fibonacci weight gives the row at i and a triangular sum.
    conv_lhs => enter [2, m, 2]; rw [fib_odd_split m]
    simp_rw [mul_add, sum_add_distrib, mul_sum]
    congr 1
    -- Reverse the triangular sum and sum each column by the hockey-stick identity.
    rw [sum_comm' (t' := range (n - i)) (s' := fun r => Ico (r + 1) (n - i + 1))
      (fun m r => by simp only [mem_range, mem_Ico]; omega)]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    rw [← sum_mul]
    congr 1
    simp_rw [show ∀ m, n - m - 2 = n - 2 - m by omega]
    rw [sum_Ico_reflect (fun t => t.choose (i - 2)) _ (by omega),
      show n - 2 + 1 - (n - i + 1) = i - 2 by omega,
      show n - 2 + 1 - (r + 1) = (n - 2 - r - 1) + 1 by omega,
      Ico_add_one_right_eq_Icc, Nat.sum_Icc_choose,
      show n - 2 - r - 1 + 1 = n - 2 - r by omega,
      show i + 1 - 2 = i - 2 + 1 by omega]

end sum_choose_mul_fib_odd_eq_choose_add_sum

set_option linter.unusedVariables false in
/-- **A recursion for binomial sums of odd-indexed Fibonacci numbers.** Let $F_k$ be the Fibonacci
numbers, with the convention $F_{-1} = 1$. For all integers $n \ge 1$ and $2 \le i \le n + 1$,
$$\sum_{m=0}^{n-i+1} \binom{n-m-1}{i-2} F_{2m-1} =
\binom{n-1}{i-2} + \sum_{j=i}^{n} \sum_{m=0}^{n-j} \binom{n-m-2}{j-2} F_{2m-1}$$
(Mansour and Shattuck's Lemma 5, identity (21)). All differences in the binomial coefficients and
in the summation bounds are nonnegative.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 5 (`integers-2025-A5-lem-5`). -/
public theorem sum_choose_mul_fib_odd_eq_choose_add_sum (n i : ℕ) (hn : 1 ≤ n)
    (hi : 2 ≤ i) (hin : i ≤ n + 1) :
    ∑ m ∈ Finset.range (n + 2 - i),
        (n - m - 1).choose (i - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1)) =
      (n - 1).choose (i - 2) +
        ∑ j ∈ Finset.Icc i n, ∑ m ∈ Finset.range (n - j + 1),
          (n - m - 2).choose (j - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1)) := by
  rw [show n + 2 - i = (n + 1 - i) + 1 by omega, sum_range_succ']
  simp only [Nat.sub_zero, ite_true, mul_one, Nat.succ_ne_zero, ite_false]
  rw [add_comm, ← sum_choose_mul_fib_odd_eq_choose_add_sum.sum_rows n i hi hin]
  congr 1

section CatalanCapacity

open Polynomial

@[expose] public section

/-- **Capacity of a word.** The capacity of a word $w = w_1 \cdots w_n$ of natural numbers,
viewed as a bargraph, is
$$\mathrm{cap}(w) = \sum_{i=1}^{n}
\max\Bigl(0, \min\bigl(\max_{j < i} w_j, \max_{j > i} w_j\bigr) - w_i\Bigr),$$
the number of cells of water held above the columns, where an empty maximum is $0$. In particular
the first and last columns hold no water.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 1, definition of capacity. -/
public def wordCapacity {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n,
    (min ((Finset.univ.filter (· < i)).sup w) ((Finset.univ.filter (i < ·)).sup w) - w i)

/-- **Catalan words.** For a natural number $n$, the set $\mathcal{A}_n$ of Catalan words of length
$n$ consists of the words $w = w_1 w_2 \cdots w_n$ of positive integers with $w_1 = 1$ and
$w_{i+1} \le w_i + 1$ for $1 \le i < n$; for $n = 0$ it contains only the empty word.

Every letter of a Catalan word of length $n$ is at most $n$, so $\mathcal{A}_n$ is finite.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 1, definition of Catalan words. -/
public def catalanWords (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun w =>
    (∀ i : Fin n, i.val = 0 → w i = 1) ∧ ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1

/-- **Characterization of Catalan words.** For a natural number $n$, let $\mathcal{A}_n$ be the
set of Catalan words of length $n$, defined as the words $w = w_1 \cdots w_n$ with letters in
$\{1, \dots, n\}$ such that $w_1 = 1$ when $n \ge 1$ and $w_{k+1} \le w_k + 1$ for $1 \le k < n$.
A word $w = w_1 \cdots w_n$ of natural numbers belongs to $\mathcal{A}_n$ if and only if
$w_k \ge 1$ for every $k$, $w_1 = 1$ when $n \ge 1$, and $w_{k+1} \le w_k + 1$ for $1 \le k < n$.
In particular, the bound $w_k \le n$ on the letters is automatic.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 1, definition of Catalan words. -/
public theorem mem_catalanWords_iff {n : ℕ} (w : Fin n → ℕ) :
    w ∈ catalanWords n ↔ (∀ i, 1 ≤ w i) ∧ (∀ i : Fin n, i.val = 0 → w i = 1) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1 := by
  simp only [catalanWords, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hb, h0, hg⟩
    exact ⟨fun i => (hb i).1, h0, hg⟩
  · rintro ⟨h1, h0, hg⟩
    have key : ∀ k (hk : k < n), w ⟨k, hk⟩ ≤ k + 1 := by
      intro k
      induction k with
      | zero => intro hk; rw [h0 ⟨0, hk⟩ rfl]
      | succ k ih =>
        intro hk
        have h₁ := hg ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
        have h₂ := ih (by omega)
        omega
    refine ⟨fun i => ⟨h1 i, ?_⟩, h0, hg⟩
    have := key i.val i.isLt
    rw [Fin.eta] at this
    omega

/-- **Capacity distribution.** For a finite set $S$ of words of length $n$ with letters in the
natural numbers, the capacity distribution of $S$ is the polynomial
$\sum_{w \in S} q^{\operatorname{cap}(w)}$ in $\mathbb{Z}[q]$, where $\operatorname{cap}(w)$ is the
capacity of $w$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 2, definition of `a(n, i; q)`. -/
public noncomputable def capacityDist {n : ℕ} (S : Finset (Fin n → ℕ)) : ℤ[X] :=
  ∑ w ∈ S, X ^ wordCapacity w

/-- **Capacity distribution as a finite sum.** Each word in $S$ contributes the monomial
$X^{\operatorname{cap}(w)}$ to the capacity distribution. -/
public theorem capacityDist_eq_sum {n : ℕ} (S : Finset (Fin n → ℕ)) :
    capacityDist S = ∑ w ∈ S, X ^ wordCapacity w := rfl

/-- **Capacity distribution of Catalan words with a given last letter.** For natural numbers $n$
and $i$, $a(n, i; q) \in \mathbb{Z}[q]$ is the capacity distribution of the Catalan words of
length $n$ whose last letter is $i$: the sum of $q^{\mathrm{cap}(w)}$ over all such words $w$,
where $\mathrm{cap}(w)$ is the capacity of $w$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 2, definition of `a(n, i; q)`. -/
public noncomputable def catalanCapacityDist (n i : ℕ) : ℤ[X] :=
  capacityDist (wordsEndingIn (catalanWords n) i)

/-- **Words with all letters at most a bound.** Given a finite set $S$ of words of length $n$
with letters in $\mathbb{N}$ and a natural number $k$, this is the set of words in $S$ all of
whose letters are at most $k$. Applied to the words of $S$ whose last letter is $k$, it gives
those whose largest letter is $k$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 2, definition of `ℬ_{n,i}`. -/
public def wordsBoundedBy {n : ℕ} (S : Finset (Fin n → ℕ)) (k : ℕ) : Finset (Fin n → ℕ) :=
  S.filter fun w => ∀ i : Fin n, w i ≤ k

/-- **Capacity distribution of Catalan words ending in their largest letter.** For natural
numbers $n$ and $i$, $b(n, i; q) \in \mathbb{Z}[q]$ is the sum of $q^{\mathrm{cap}(w)}$, where
$\mathrm{cap}(w)$ is the capacity of $w$, over the Catalan words $w$ of length $n$ whose last
letter is $i$ and all of whose letters are at most $i$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 2, definition of `b(n, i; q)`. -/
public noncomputable def catalanMaxEndCapacityDist (n i : ℕ) : ℤ[X] :=
  capacityDist (wordsBoundedBy (wordsEndingIn (catalanWords n) i) i)

/-- **Characterization of zero capacity.** A word has capacity zero exactly when, at every
position, either every letter to its left or every letter to its right is at most its height. -/
public theorem wordCapacity_eq_zero_iff {n : ℕ} (w : Fin n → ℕ) :
    wordCapacity w = 0 ↔ ∀ k, (∀ j, j < k → w j ≤ w k) ∨ (∀ j, k < j → w j ≤ w k) := by
  simp only [wordCapacity, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Nat.sub_eq_zero_iff_le, min_le_iff, Finset.sup_le_iff, Finset.mem_filter, true_and]

private theorem wordsEndingIn_succ {n k : ℕ} (S : Finset (Fin (n + 1) → ℕ)) :
    wordsEndingIn S k = S.filter fun w => w (Fin.last n) = k := by
  ext w
  rw [mem_wordsEndingIn_iff, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.succ_pos n, h⟩⟩

private theorem capacityDist_eval_zero_eq_card {n : ℕ} (S : Finset (Fin n → ℕ)) :
    (capacityDist S).eval 0 = ((S.filter fun w => wordCapacity w = 0).card : ℤ) := by
  rw [capacityDist, eval_finsetSum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [zero_pow_eq]

namespace catalanCapacityDist_eval_zero

/-! A word has capacity zero exactly when no letter lies strictly below letters on both of its
sides. Appending a letter at most the current last letter keeps the capacity-zero words, and
appending a larger letter leaves only the weakly increasing words. -/

private theorem wordCapacity_snoc_eq_zero_iff {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    wordCapacity (Fin.snoc (α := fun _ => ℕ) w a) = 0 ↔
      ∀ k, (∀ j, j < k → w j ≤ w k) ∨ ((∀ j, k < j → w j ≤ w k) ∧ a ≤ w k) := by
  have h (i : Fin n) : ¬Fin.last n < i.castSucc := not_lt.mpr (Fin.castSucc_lt_last i).le
  rw [wordCapacity_eq_zero_iff, Fin.forall_fin_succ']
  simp [Fin.forall_fin_succ', Fin.castSucc_lt_last, h]

private theorem wordCapacity_snoc_eq_zero_iff_of_le {n : ℕ} (w : Fin (n + 1) → ℕ) {a : ℕ}
    (ha : a ≤ w (Fin.last n)) :
    wordCapacity (Fin.snoc (α := fun _ => ℕ) w a) = 0 ↔ wordCapacity w = 0 := by
  rw [wordCapacity_snoc_eq_zero_iff, wordCapacity_eq_zero_iff]
  refine forall_congr' fun k => or_congr_right ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases (Fin.le_last k).lt_or_eq with hk | rfl
  · exact ha.trans (h _ hk)
  · exact ha

private theorem le_last_of_mono {n : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : ∀ k j, j < k → w j ≤ w k) (j : Fin (n + 1)) : w j ≤ w (Fin.last n) := by
  rcases (Fin.le_last j).lt_or_eq with hj | rfl
  · exact hw _ _ hj
  · exact le_rfl

private theorem wordCapacity_snoc_eq_zero_iff_of_lt {n : ℕ} (w : Fin (n + 1) → ℕ) {a : ℕ}
    (ha : w (Fin.last n) < a) :
    wordCapacity (Fin.snoc (α := fun _ => ℕ) w a) = 0 ↔ ∀ k j, j < k → w j ≤ w k := by
  rw [wordCapacity_snoc_eq_zero_iff]
  refine ⟨fun h => ?_, fun h k => Or.inl (h k)⟩
  -- The last letter is preceded only by smaller letters, as the appended letter exceeds it.
  have hlast : ∀ j, w j ≤ w (Fin.last n) := by
    rcases h (Fin.last n) with h' | h'
    · intro j
      rcases (Fin.le_last j).lt_or_eq with hj | rfl
      · exact h' j hj
      · exact le_rfl
    · exact absurd h'.2 (not_le.mpr ha)
  intro k
  rcases h k with h' | h'
  · exact h'
  · exact absurd (h'.2.trans (hlast k)) (not_le.mpr ha)

private theorem mono_snoc_iff {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    (∀ k j, j < k → Fin.snoc (α := fun _ => ℕ) w a j ≤ Fin.snoc (α := fun _ => ℕ) w a k) ↔
      (∀ k j, j < k → w j ≤ w k) ∧ ∀ j, w j ≤ a := by
  have h (i : Fin n) : ¬Fin.last n < i.castSucc := not_lt.mpr (Fin.castSucc_lt_last i).le
  simp [Fin.forall_fin_succ', Fin.castSucc_lt_last, h]

/-! Catalan words of length $n + 2$ ending in $a \ge 1$ are the Catalan words of length $n + 1$
whose last letter is at least $a - 1$, followed by $a$. -/

private theorem mem_catalanWords_succ_iff {m : ℕ} (w : Fin (m + 1) → ℕ) :
    w ∈ catalanWords (m + 1) ↔
      (∀ i, 1 ≤ w i) ∧ w 0 = 1 ∧ ∀ i : Fin m, w i.succ ≤ w i.castSucc + 1 := by
  rw [mem_catalanWords_iff]
  refine and_congr_right fun _ => and_congr ⟨fun h => h 0 rfl, fun h i hi => ?_⟩
    ⟨fun h i => h _ _ (by simp), fun h i j hij => ?_⟩
  · rwa [show i = 0 from Fin.ext hi]
  · have hi : i.val < m := by omega
    have := h ⟨i.val, hi⟩
    rwa [show (⟨i.val, hi⟩ : Fin m).castSucc = i from Fin.ext rfl,
      show (⟨i.val, hi⟩ : Fin m).succ = j from Fin.ext (by simp [hij])] at this

private theorem snoc_mem_catalanWords {n : ℕ} (w : Fin (n + 1) → ℕ) (a : ℕ) :
    Fin.snoc (α := fun _ => ℕ) w a ∈ catalanWords (n + 2) ↔
      w ∈ catalanWords (n + 1) ∧ 1 ≤ a ∧ a ≤ w (Fin.last n) + 1 := by
  have h0 : Fin.snoc (α := fun _ => ℕ) w a 0 = w 0 :=
    Fin.snoc_castSucc (α := fun _ => ℕ) (p := w) (x := a) (i := 0)
  rw [mem_catalanWords_succ_iff, mem_catalanWords_succ_iff, h0]
  simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc,
    Fin.succ_last]
  tauto

private theorem letter_mem_Icc {n : ℕ} {w : Fin n → ℕ} (hw : w ∈ catalanWords n) (i : Fin n) :
    w i ∈ Finset.Icc 1 n := by
  simp only [catalanWords, Finset.mem_filter, Fintype.mem_piFinset] at hw
  exact hw.1 i

private theorem card_filter_last_eq {n : ℕ} (P : (Fin (n + 2) → ℕ) → Prop) [DecidablePred P]
    {a : ℕ} (ha : 1 ≤ a) :
    ((catalanWords (n + 2)).filter fun w => w (Fin.last (n + 1)) = a ∧ P w).card =
      ((catalanWords (n + 1)).filter fun w =>
        a ≤ w (Fin.last n) + 1 ∧ P (Fin.snoc (α := fun _ => ℕ) w a)).card := by
  symm
  apply Finset.card_nbij' (fun w => Fin.snoc (α := fun _ => ℕ) w a) Fin.init
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
    exact ⟨(snoc_mem_catalanWords w a).mpr ⟨hw.1, ha, hw.2.1⟩, Fin.snoc_last .., hw.2.2⟩
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
    obtain ⟨hmem, hlast, hP⟩ := hw
    rw [← Fin.snoc_init_self w, hlast, snoc_mem_catalanWords] at hmem
    refine ⟨hmem.1, hmem.2.2, ?_⟩
    rw [← hlast, Fin.snoc_init_self]
    exact hP
  · intro w _
    exact Fin.init_snoc ..
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter] at hw
    rw [← hw.2.1]
    exact Fin.snoc_init_self w

/-- The weakly increasing Catalan words of length $n + 1$ ending in $k + 1$ are counted by
$\binom{n}{k}$: they rise by one at exactly $k$ of their $n$ steps. -/
private theorem card_mono : ∀ n k : ℕ,
    ((catalanWords (n + 1)).filter fun w =>
      w (Fin.last n) = k + 1 ∧ ∀ i j, j < i → w j ≤ w i).card = n.choose k
  | 0, 0 => by decide
  | 0, k + 1 => by
    rw [Nat.choose_zero_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw h
    have := ((mem_catalanWords_succ_iff w).mp hw).2.1
    rw [show Fin.last 0 = 0 from rfl] at h
    omega
  | n + 1, k => by
    rw [card_filter_last_eq _ (by omega : 1 ≤ k + 1), Finset.filter_congr
      (q := fun w => (w (Fin.last n) = k + 1 ∧ ∀ i j, j < i → w j ≤ w i) ∨
        (w (Fin.last n) = k ∧ ∀ i j, j < i → w j ≤ w i)) fun w _ => ?_]
    · rw [Finset.filter_or, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun w _ h1 h2 => by omega), card_mono n k]
      rcases k with _ | k
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw h => ?_)]
        · simp
        · have := ((mem_catalanWords_succ_iff w).mp hw).1 (Fin.last n)
          omega
      · rw [card_mono n k, Nat.choose_succ_succ', add_comm]
    · rw [mono_snoc_iff]
      constructor
      · rintro ⟨hk, hm, hle⟩
        have := hle (Fin.last n)
        by_cases h : w (Fin.last n) = k + 1
        · exact Or.inl ⟨h, hm⟩
        · exact Or.inr ⟨by omega, hm⟩
      · rintro (⟨hl, hm⟩ | ⟨hl, hm⟩) <;>
          exact ⟨by omega, hm, fun j => (le_last_of_mono hm j).trans (by omega)⟩

/-- The last-letter decomposition at capacity zero: for $i \ge 2$, a Catalan word of length
$n + 2$ ending in $i$ with capacity zero is a capacity-zero Catalan word ending in some $j \ge i$
followed by $i$, or a weakly increasing Catalan word ending in $i - 1$ followed by $i$. -/
private theorem card_zero_succ_succ (n i : ℕ) (hi : 2 ≤ i) :
    ((wordsEndingIn (catalanWords (n + 2)) i).filter fun w => wordCapacity w = 0).card =
      ∑ j ∈ Finset.Icc i (n + 1),
        ((wordsEndingIn (catalanWords (n + 1)) j).filter fun w => wordCapacity w = 0).card +
      n.choose (i - 2) := by
  rw [wordsEndingIn_succ, Finset.filter_filter, card_filter_last_eq _ (by omega : 1 ≤ i),
    Finset.filter_congr (q := fun w => (i ≤ w (Fin.last n) ∧ wordCapacity w = 0) ∨
        (w (Fin.last n) = i - 2 + 1 ∧ ∀ k j, j < k → w j ≤ w k)) fun w _ => ?_]
  · rw [Finset.filter_or, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun w _ h1 h2 => by omega), card_mono n (i - 2),
      Finset.card_eq_sum_card_fiberwise (f := fun w => w (Fin.last n))
        (t := Finset.Icc i (n + 1)) fun w hw => ?_]
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [wordsEndingIn_succ, Finset.filter_filter, Finset.filter_filter]
      refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
      rw [Finset.mem_Icc] at hj
      constructor
      · rintro ⟨⟨_, h0⟩, hj'⟩
        exact ⟨hj', h0⟩
      · rintro ⟨hj', h0⟩
        exact ⟨⟨hj' ▸ hj.1, h0⟩, hj'⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hw ⊢
      exact ⟨hw.2.1, (Finset.mem_Icc.mp (letter_mem_Icc hw.1 (Fin.last n))).2⟩
  · constructor
    · rintro ⟨hle, h0⟩
      by_cases h : i ≤ w (Fin.last n)
      · exact Or.inl ⟨h, (wordCapacity_snoc_eq_zero_iff_of_le w h).mp h0⟩
      · exact Or.inr ⟨by omega, (wordCapacity_snoc_eq_zero_iff_of_lt w (by omega)).mp h0⟩
    · rintro (⟨hle, h0⟩ | ⟨hl, hm⟩)
      · exact ⟨by omega, (wordCapacity_snoc_eq_zero_iff_of_le w hle).mpr h0⟩
      · exact ⟨by omega, (wordCapacity_snoc_eq_zero_iff_of_lt w (by omega)).mpr hm⟩

private theorem card_zero_eq : ∀ n i : ℕ, 2 ≤ i → i ≤ n →
    ((wordsEndingIn (catalanWords n) i).filter fun w => wordCapacity w = 0).card =
      ∑ m ∈ Finset.range (n - i + 1),
        (n - m - 2).choose (i - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1))
  | 0, _, hi, hin => by omega
  | 1, _, hi, hin => by omega
  | n + 2, i, hi, hin => by
    rw [card_zero_succ_succ n i hi, show n + 2 - i + 1 = n + 1 + 2 - i by omega]
    simp only [show ∀ m, n + 2 - m - 2 = n + 1 - m - 1 from fun m => by omega]
    -- The binomial sums of odd Fibonacci numbers satisfy the same recurrence.
    rw [sum_choose_mul_fib_odd_eq_choose_add_sum (n + 1) i (by omega) hi (by omega),
      show n + 1 - 1 = n from rfl, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact card_zero_eq (n + 1) j (by omega) hj.2

end catalanCapacityDist_eval_zero

open catalanCapacityDist_eval_zero in
/-- **Zero-capacity Catalan words with a given last letter.** For $2 \le i \le n$, let
$a(n, i; q)$ be the capacity distribution of the Catalan words of length $n$ ending in $i$, so that
$a(n, i; 0)$ is the number of those words with capacity $0$. Then
$$
a(n, i; 0) = \sum_{m=0}^{n-i} \binom{n-m-2}{i-2} F_{2m-1},
$$
where $F_k$ is the $k$-th Fibonacci number ($F_1 = F_2 = 1$) and $F_{-1} = 1$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 3 (`integers-2025-A5-thm-3`). -/
public theorem catalanCapacityDist_eval_zero (n i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) :
    (catalanCapacityDist n i).eval 0 =
      ∑ m ∈ Finset.range (n - i + 1),
        (((n - m - 2).choose (i - 2) * (if m = 0 then 1 else Nat.fib (2 * m - 1)) : ℕ) : ℤ) := by
  rw [catalanCapacityDist, capacityDist_eval_zero_eq_card, card_zero_eq n i hi hin, Nat.cast_sum]

namespace catalanCapacityDist_boundary

open catalanCapacityDist_eval_zero

-- Appending a letter no taller than any existing one cannot add water.
private theorem wordCapacity_snoc_of_le {n : ℕ} (w : Fin n → ℕ) {a : ℕ}
    (ha : ∀ i, a ≤ w i) : wordCapacity (Fin.snoc (α := fun _ => ℕ) w a) = wordCapacity w := by
  let v := Fin.snoc (α := fun _ => ℕ) w a
  change wordCapacity v = wordCapacity w
  have hlast : (univ.filter (Fin.last n < ·)).sup v = 0 := by
    rw [filter_eq_empty_iff.mpr fun i _ => not_lt_of_ge (Fin.le_last i)]
    rfl
  simp only [wordCapacity, Fin.sum_univ_castSucc, hlast, _root_.min_zero, Nat.zero_sub,
    Nat.add_zero]
  refine sum_congr rfl fun i _ => ?_
  have hleft : (univ.filter (· < i.castSucc)).sup v = (univ.filter (· < i)).sup w := by
    apply eq_of_forall_ge_iff
    intro b
    have h : ¬Fin.last n < i.castSucc := not_lt_of_ge (Fin.le_last i.castSucc)
    simp [Finset.sup_le_iff, Fin.forall_fin_succ', v, h]
  have hright : (univ.filter (i.castSucc < ·)).sup v = max ((univ.filter (i < ·)).sup w) a := by
    apply eq_of_forall_ge_iff
    intro b
    simp [Finset.sup_le_iff, Fin.forall_fin_succ', v, Fin.castSucc_lt_last, max_le_iff]
  rw [hleft, hright, show v i.castSucc = w i from Fin.snoc_castSucc ..]
  -- The right maximum may rise to a, but not above the height of this column.
  rcases le_total ((univ.filter (i < ·)).sup w) a with h | h
  · rw [max_eq_right h, Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (ha i)),
      Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (h.trans (ha i)))]
  · rw [max_eq_left h]

/-- **Appending a final one preserves the capacity distribution.** Let $S$ and $T$ be finite sets
of words over $\mathbb{N}$ of lengths $n+1$ and $n+2$, respectively. Suppose every letter of every
word in $S$ is at least $1$, every word in $T$ ends in $1$, and appending $1$ to a word of length
$n+1$ gives a word in $T$ exactly when the original word lies in $S$. Then $S$ and $T$ have the same
capacity distribution. -/
private theorem capacityDist_snoc_one {n : ℕ} {S : Finset (Fin (n + 1) → ℕ)}
    {T : Finset (Fin (n + 2) → ℕ)} (hpos : ∀ w ∈ S, ∀ i, 1 ≤ w i)
    (hmem : ∀ w, Fin.snoc (α := fun _ => ℕ) w 1 ∈ T ↔ w ∈ S)
    (hlast : ∀ w ∈ T, w (Fin.last (n + 1)) = 1) :
    capacityDist T = capacityDist S := by
  have hsnoc (w) (hw : w ∈ T) : Fin.snoc (α := fun _ => ℕ) (Fin.init w) 1 = w :=
    calc
      Fin.snoc (α := fun _ => ℕ) (Fin.init w) 1 = Fin.snoc (Fin.init w) (w (Fin.last (n + 1))) :=
        congrArg _ (hlast w hw).symm
      _ = w := Fin.snoc_init_self w
  rw [capacityDist, capacityDist]
  -- Appending 1 is a capacity-preserving bijection, with inverse Fin.init.
  symm
  apply Finset.sum_nbij' (Fin.snoc (α := fun _ => ℕ) · 1) Fin.init
  · intro w hw
    exact (hmem w).mpr hw
  · intro w hw
    rw [← hmem, hsnoc w hw]
    exact hw
  · intro w _
    exact Fin.init_snoc ..
  · intro w hw
    exact hsnoc w hw
  · intro w hw
    rw [wordCapacity_snoc_of_le w (hpos w hw)]

private theorem dist_succ_succ_one (n : ℕ) :
    catalanCapacityDist (n + 2) 1 = capacityDist (catalanWords (n + 1)) := by
  rw [catalanCapacityDist, wordsEndingIn_succ]
  refine capacityDist_snoc_one (fun w hw => ((mem_catalanWords_iff w).mp hw).1) (fun w => ?_)
    (fun w hw => (mem_filter.mp hw).2)
  simp [snoc_mem_catalanWords]

private theorem wordsEndingIn_length (n : ℕ) :
    wordsEndingIn (catalanWords (n + 1)) (n + 1) = {fun i => i.val + 1} := by
  rw [wordsEndingIn_succ, eq_singleton_iff_unique_mem]
  refine ⟨mem_filter.mpr ⟨(mem_catalanWords_succ_iff _).mpr
    ⟨fun i => Nat.succ_pos _, rfl, fun i => le_rfl⟩, rfl⟩, ?_⟩
  intro w hw
  obtain ⟨hw, hlast⟩ := mem_filter.mp hw
  obtain ⟨_, hhead, hstep⟩ := (mem_catalanWords_succ_iff w).mp hw
  -- The letter plus the number of steps remaining is antitone and has equal endpoints.
  have hanti : Antitone (fun i : Fin (n + 1) => w i + (n - i.val)) := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    have h := hstep i
    simp only [Fin.val_succ, Fin.val_castSucc]
    have hi := i.isLt
    omega
  funext i
  have h₁ := hanti (Fin.zero_le i)
  have h₂ := hanti (Fin.le_last i)
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last, Nat.sub_self, Nat.add_zero, hhead, hlast]
    at h₁ h₂
  have hi := i.isLt
  omega

private theorem wordsBoundedBy_one (n : ℕ) :
    wordsBoundedBy (wordsEndingIn (catalanWords (n + 1)) 1) 1 = {fun _ => 1} := by
  rw [wordsEndingIn_succ, wordsBoundedBy, filter_filter, eq_singleton_iff_unique_mem]
  refine ⟨mem_filter.mpr ⟨(mem_catalanWords_succ_iff _).mpr
    ⟨fun _ => le_rfl, rfl, fun _ => by decide⟩, rfl, fun _ => le_rfl⟩, ?_⟩
  intro w hw
  obtain ⟨hw, _, hle⟩ := mem_filter.mp hw
  funext i
  exact le_antisymm (hle i) (((mem_catalanWords_iff w).mp hw).1 i)

private theorem capacityDist_singleton_of_mono {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w) :
    capacityDist {w} = 1 := by
  have hzero := (wordCapacity_eq_zero_iff w).mpr fun _ => Or.inl fun _ h => hw h.le
  simp [capacityDist, hzero]

end catalanCapacityDist_boundary

open catalanCapacityDist_boundary catalanCapacityDist_eval_zero in
/-- **Boundary values of the capacity distributions on Catalan words.** Write $a(n, i)$ for the
capacity distribution of the Catalan words of length $n$ ending in $i$, $b(n, i)$ for that of
those Catalan words of length $n$ ending in $i$ whose largest letter is $i$, and $a(n)$ for the
capacity distribution of all Catalan words of length $n$. For every $n \ge 1$,
$a(n, n) = b(n, 1) = b(n, n) = 1$, and if $n \ge 2$ then $a(n, 1) = a(n - 1)$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 2 (`integers-2025-A5-lem-2`). -/
public theorem catalanCapacityDist_boundary (n : ℕ) (hn : 1 ≤ n) :
    (2 ≤ n → catalanCapacityDist n 1 = capacityDist (catalanWords (n - 1))) ∧
      catalanCapacityDist n n = 1 ∧ catalanMaxEndCapacityDist n 1 = 1 ∧
        catalanMaxEndCapacityDist n n = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hdiag : catalanCapacityDist (n + 1) (n + 1) = 1 := by
    rw [catalanCapacityDist, wordsEndingIn_length]
    exact capacityDist_singleton_of_mono (fun _ _ h => Nat.succ_le_succ h)
  refine ⟨?_, hdiag, ?_, ?_⟩
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact dist_succ_succ_one m
  · rw [catalanMaxEndCapacityDist, wordsBoundedBy_one]
    exact capacityDist_singleton_of_mono (fun _ _ _ => le_rfl)
  · have hbound : ∀ w ∈ wordsEndingIn (catalanWords (n + 1)) (n + 1), ∀ i, w i ≤ n + 1 := by
      intro w hw i
      rw [wordsEndingIn_succ] at hw
      exact (mem_Icc.mp (letter_mem_Icc (mem_filter.mp hw).1 i)).2
    rw [catalanMaxEndCapacityDist, wordsBoundedBy, filter_eq_self.mpr hbound]
    exact hdiag


namespace catalanWords_zero_capacity_count

open catalanCapacityDist_eval_zero

-- Partition by last letter before evaluating the capacity polynomial.
private theorem total_by_last (n : ℕ) :
    capacityDist (catalanWords (n + 1)) =
      ∑ i ∈ Finset.Icc 1 (n + 1), catalanCapacityDist (n + 1) i := by
  simp_rw [catalanCapacityDist, wordsEndingIn_succ, capacityDist]
  exact (Finset.sum_fiberwise_of_maps_to
    (s := catalanWords (n + 1)) (t := Finset.Icc 1 (n + 1))
    (g := fun w => w (Fin.last n)) (fun _ hw => letter_mem_Icc hw (Fin.last n))
    (fun w => (Polynomial.X : ℤ[X]) ^ wordCapacity w)).symm

-- The last letters at least two give the even Fibonacci number in the double-sum identity.
private theorem eval_tail (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 (n + 2), (catalanCapacityDist (n + 2) i).eval 0 =
      (Nat.fib (2 * (n + 1)) : ℤ) := by
  rw [fib_two_mul_eq_sum_sum_choose_mul_fib_odd (n + 1) (by omega), Nat.cast_sum]
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [catalanCapacityDist_eval_zero _ _ hi.1 hi.2, Nat.cast_sum]
    rw [show n + 1 - (i - 1) + 1 = n + 2 - i + 1 by omega]
    apply Finset.sum_congr rfl
    intro m _
    rw [show n + 1 - m - 1 = n + 2 - m - 2 by omega, show i - 1 - 1 = i - 2 by omega]

private theorem eval_total (n : ℕ) :
    (capacityDist (catalanWords (n + 1))).eval 0 = (Nat.fib (2 * n + 1) : ℤ) := by
  induction n with
  | zero =>
    have h := (catalanCapacityDist_boundary 1 le_rfl).2.1
    rw [total_by_last 0]
    norm_num [h]
  | succ n ih =>
    have hsplit : (capacityDist (catalanWords (n + 2))).eval 0 =
        ∑ i ∈ Finset.Icc 1 (n + 2), (catalanCapacityDist (n + 2) i).eval 0 := by
      rw [total_by_last (n + 1), Polynomial.eval_finsetSum]
    have hs : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hprev := (catalanCapacityDist_boundary (n + 2) (by omega)).1 (by omega)
    rw [show n + 2 - 1 = n + 1 by omega] at hprev
    rw [hsplit, hs, Finset.sum_insert (by simp), hprev, ih, eval_tail]
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.cast_add, add_comm]

end catalanWords_zero_capacity_count

open catalanWords_zero_capacity_count in
/-- **Catalan words of capacity zero.** Let $F_k$ be the Fibonacci numbers, with $F_0 = 0$ and
$F_1 = 1$. For $n \ge 1$, let $a(n, 1; q)$ be the capacity distribution on Catalan words of length
$n$ ending in $1$, and let $a(n; q) = \sum_{w \in \mathcal{A}_n} q^{\operatorname{cap}(w)}$ be the
capacity distribution on the set $\mathcal{A}_n$ of all Catalan words of length $n$. Then
$a(n, 1; 0)$, the number of Catalan words of length $n$ ending in $1$ with capacity $0$, is $1$ if
$n = 1$ and $F_{2n-3}$ if $n \ge 2$, and $a(n; 0)$, the number of Catalan words of length $n$ with
capacity $0$, is $F_{2n-1}$.

The value $1$ for $n = 1$ is $F_{2n-3}$ under the convention $F_{-1} = 1$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 3 (`integers-2025-A5-thm-3`). -/
public theorem catalanWords_zero_capacity_count (n : ℕ) (hn : 1 ≤ n) :
    (catalanCapacityDist n 1).eval 0 = ((if n = 1 then 1 else Nat.fib (2 * n - 3) : ℕ) : ℤ) ∧
      (capacityDist (catalanWords n)).eval 0 = (Nat.fib (2 * n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨?_, ?_⟩
  · cases m with
    | zero =>
      have h := (catalanCapacityDist_boundary 1 le_rfl).2.1
      simp [h]
    | succ m =>
      have h := (catalanCapacityDist_boundary (m + 2) (by omega)).1 (by omega)
      rw [show m + 2 - 1 = m + 1 by omega] at h
      rw [h, eval_total m, ite_eq_right (by omega : m + 1 + 1 ≠ 1),
        show 2 * (m + 1 + 1) - 3 = 2 * m + 1 by omega]
  · simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using eval_total m

private abbrev beforeCap {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (· < i)).sup w

private abbrev afterCap {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (i < ·)).sup w

private abbrev capDepth {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  min (beforeCap w i) (afterCap w i) - w i

private theorem first_crossing {n : ℕ} (w : Fin n → ℕ)
    (grow : ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1)
    (start : Fin n) (k : ℕ) (hlo : w start < k)
    (hhi : ∃ j : Fin n, start ≤ j ∧ k ≤ w j) :
    ∃ i : Fin n, start < i ∧ w i = k ∧ ∀ j : Fin n, start ≤ j → j < i → w j < k := by
  classical
  let P (j : ℕ) := ∃ hj : j < n, start.val ≤ j ∧ k ≤ w ⟨j, hj⟩
  have hex : ∃ j, P j := by
    obtain ⟨j, hj, hw⟩ := hhi
    exact ⟨j.val, j.isLt, hj, hw⟩
  obtain ⟨hf, hstart, hval⟩ := Nat.find_spec hex
  let i : Fin n := ⟨Nat.find hex, hf⟩
  change k ≤ w i at hval
  have hsi : start < i := by
    apply lt_of_le_of_ne (show start ≤ i from hstart)
    intro e
    exact (not_le_of_gt hlo) (e ▸ hval)
  have hlt (j : Fin n) (hsj : start ≤ j) (hji : j < i) : w j < k := by
    by_contra! hn
    exact (not_le_of_gt (show j.val < Nat.find hex from hji))
      (Nat.find_min' hex ⟨j.isLt, hsj, hn⟩)
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hjv : start ≤ j := by
    change start.val ≤ i.val - 1
    exact Nat.le_sub_one_of_lt hsi
  have hji : j < i := by
    change i.val - 1 < i.val
    omega
  have hjstep := grow j i (by
    change i.val = i.val - 1 + 1
    omega)
  exact ⟨i, hsi, by have := hlt j hjv hji; omega, hlt⟩

private theorem first_record {n : ℕ} (w : Fin n → ℕ) (hw : w ∈ catalanWords n)
    (p : Fin n) {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ w p) :
    ∃ i : Fin n, i ≤ p ∧ w i = k ∧ ∀ j : Fin n, j < i → w j < k := by
  obtain ⟨_, hzero, hstep⟩ := (mem_catalanWords_iff w).mp hw
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  have hz : w z = 1 := hzero z rfl
  have hzle (j : Fin n) : z ≤ j := show 0 ≤ j.val from Nat.zero_le _
  by_cases e : k = 1
  · exact ⟨z, hzle p, hz.trans e.symm, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
  · obtain ⟨i, _, hi, hn⟩ := first_crossing w hstep z k (by omega) ⟨p, hzle p, hkp⟩
    refine ⟨i, le_of_not_gt fun h => (not_le_of_gt (hn p (hzle p) h)) hkp,
      hi, fun j hj => hn j (hzle j) hj⟩

-- A record column has no water above it.
private theorem record_depth_zero {n : ℕ} (w : Fin n → ℕ) (i : Fin n)
    (h : ∀ j : Fin n, j < i → w j < w i) : capDepth w i = 0 := by
  apply Nat.sub_eq_zero_of_le ((min_le_left _ _).trans _)
  exact Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).le

-- In the first ascent from a deepest column to its water level, the two sides cannot
-- both lift the ceiling: either the right maximum decreases or no new left record is made.
private theorem depth_le_on_crossing {n : ℕ} (w : Fin n → ℕ) {i j : Fin n} {k : ℕ}
    (hij : i < j) (hj : w j = k) (hk : k ≤ min (beforeCap w i) (afterCap w i))
    (hpre : ∀ l : Fin n, i ≤ l → l < j → w l < k) :
    capDepth w j ≤ min (beforeCap w i) (afterCap w i) - k := by
  let H := min (beforeCap w i) (afterCap w i)
  suffices hc : min (beforeCap w j) (afterCap w j) ≤ H by
    exact hj.symm ▸ Nat.sub_le_sub_right hc (w j)
  by_cases hl : beforeCap w i ≤ H
  · apply (min_le_left _ _).trans
    refine Finset.sup_le fun p hp => ?_
    by_cases hpi : p < i
    · have hb : w p ≤ beforeCap w i :=
        Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpi⟩)
      exact hb.trans hl
    · exact (hpre p (le_of_not_gt hpi) (Finset.mem_filter.mp hp).2).le.trans hk
  · have hr : afterCap w i ≤ H :=
      (min_le_iff.mp (le_rfl : min (beforeCap w i) (afterCap w i) ≤ H)).resolve_left hl
    apply (min_le_right _ _).trans
    exact (Finset.sup_mono (by
      intro p hp
      have hright : i < p := hij.trans (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright⟩)).trans hr

private theorem twice_sum_succ_range (d : ℕ) :
    2 * (∑ k ∈ Finset.range d, (k + 1)) = d * (d + 1) := by
  have h := Finset.sum_range_id_mul_two (d + 1)
  rw [Finset.sum_range_succ' (fun k : ℕ => k) d] at h
  change ((∑ k ∈ Finset.range d, (k + 1)) + 0) * 2 = (d + 1) * (d + 1 - 1) at h
  simpa only [add_zero, Nat.add_sub_cancel, mul_comm] using h

private def ridgeWord {n : ℕ} (d : ℕ) (i : Fin n) : ℕ :=
  if i.val < d + 1 then i.val + 1 else 1 + (i.val - (n - d - 1))

-- If only the record columns and the first ascent lose depth, the records
-- fill the initial ramp, the ascent fills the final ramp, and the rest are ones.
private theorem ridgeWord_of_depth_deficits {n d : ℕ} (w : Fin n → ℕ)
    (hw : w ∈ catalanWords n) (i : Fin n) (hd : 0 < d)
    (left : Fin (d + 1) → Fin n) (right : Fin d → Fin n)
    (hLlt : ∀ a, left a < i) (hRgt : ∀ a, i < right a)
    (hLw : ∀ a, w (left a) = a.val + 1) (hRw : ∀ a, w (right a) = a.val + 2)
    (hLpre : ∀ a j, j < left a → w j < a.val + 1)
    (hRpre : ∀ a j, i ≤ j → j < right a → w j < a.val + 2)
    (hgap : ∀ j, (∀ a, left a ≠ j) → (∀ a, right a ≠ j) → capDepth w j = d) :
    w = ridgeWord d := by
  obtain ⟨hpos, hzero, hstep⟩ := (mem_catalanWords_iff w).mp hw
  have located (j : Fin n) (hj : capDepth w j < d) :
      (∃ a, left a = j) ∨ ∃ a, right a = j := by
    by_cases hl : ∃ a, left a = j
    · exact Or.inl hl
    · refine Or.inr ?_
      by_contra hr
      exact (Nat.ne_of_lt hj) (hgap j (fun a ha => hl ⟨a, ha⟩) (fun a ha => hr ⟨a, ha⟩))
  have height_le (j : Fin n) : w j ≤ d + 1 := by
    by_contra! hj
    obtain ⟨p, _, hp, hpre⟩ := first_record w hw j (by omega : 1 ≤ d + 2) (by omega)
    have hz := record_depth_zero w p (fun k hk => (hpre k hk).trans_eq hp.symm)
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := located p (by rw [hz]; exact hd)
    · have := hLw a
      have := a.isLt
      omega
    · have := hRw a
      have := a.isLt
      omega
  have gap_one (j : Fin n) (hl : ∀ a, left a ≠ j) (hr : ∀ a, right a ≠ j) : w j = 1 := by
    have hj := hgap j hl hr
    change min (beforeCap w j) (afterCap w j) - w j = d at hj
    have hbefore : beforeCap w j ≤ d + 1 := Finset.sup_le fun k _ => height_le k
    have hmin : min (beforeCap w j) (afterCap w j) ≤ d + 1 :=
      (min_le_left _ _).trans hbefore
    have := hpos j
    omega
  let top : Fin (d + 1) := ⟨d, by omega⟩
  let peak := left top
  have hpeak : w peak = d + 1 := hLw top
  have left_le (a : Fin (d + 1)) : left a ≤ peak := by
    by_contra! ha
    have := hLpre a peak ha
    have := a.isLt
    omega
  have prefix_record (j : Fin n) (hj : j ≤ peak) : ∃ a, left a = j := by
    have hbefore : beforeCap w j ≤ d := by
      apply Finset.sup_le
      intro k hk
      have hkp : k < peak := ((Finset.mem_filter.mp hk).2).trans_le hj
      have h := hLpre top k hkp
      change w k < d + 1 at h
      omega
    have hbound : min (beforeCap w j) (afterCap w j) ≤ d :=
      (min_le_left _ _).trans hbefore
    have hdepth : capDepth w j < d := by
      change min (beforeCap w j) (afterCap w j) - w j < d
      have := hpos j
      omega
    obtain h | ⟨a, ha⟩ := located j hdepth
    · exact h
    · exact ((hRgt a).not_ge (ha ▸ hj.trans (hLlt top).le)).elim
  have left_ramp (k : ℕ) : ∀ j : Fin n, j.val = k → j ≤ peak → w j = k + 1 := by
    induction k with
    | zero => intro j hj _; exact hzero j hj
    | succ k ih =>
      intro j hj hp
      let prev : Fin n := ⟨k, by have := j.isLt; omega⟩
      have hpj : prev < j := show k < j.val by omega
      obtain ⟨a, rfl⟩ := prefix_record j hp
      have ih' := ih prev rfl (hpj.le.trans hp)
      have hlt := hLpre a prev hpj
      have hnext := hstep prev (left a) hj
      have := hLw a
      omega
  have hpeak_index : peak.val = d := by
    have := left_ramp peak.val peak rfl le_rfl
    omega
  have right_prev (a : Fin d) (ha : 0 < a.val) :
      (right a).val = (right ⟨a.val - 1, by have := a.isLt; omega⟩).val + 1 := by
    let prev : Fin n := ⟨(right a).val - 1, by have := (right a).isLt; omega⟩
    have hi : i.val < (right a).val := hRgt a
    have hip : i ≤ prev := show i.val ≤ (right a).val - 1 by omega
    have hpa : prev < right a := show (right a).val - 1 < (right a).val by omega
    have hnext := hstep prev (right a) (by change _ = (right a).val - 1 + 1; omega)
    have hpre := hRpre a prev hip hpa
    have hv : w prev = a.val + 1 := by have := hRw a; omega
    have hleft (b : Fin (d + 1)) : left b ≠ prev := ((hLlt b).trans_le hip).ne
    obtain ⟨b, hb⟩ : ∃ b, right b = prev := by
      by_contra hn
      have : w prev = 1 := gap_one prev hleft (fun b h => hn ⟨b, h⟩)
      omega
    have hbval : b.val = a.val - 1 := by
      have h := hRw b
      rw [hb] at h
      omega
    have he : b = ⟨a.val - 1, by have := a.isLt; omega⟩ := Fin.ext hbval
    rw [← he, hb]
    change _ = (right a).val - 1 + 1
    omega
  let zero : Fin d := ⟨0, hd⟩
  have suffix (k : ℕ) : ∀ a : Fin d, a.val = k → (right a).val = (right zero).val + k := by
    induction k with
    | zero =>
      intro a ha
      rw [show a = zero from Fin.ext ha, add_zero]
    | succ k ih =>
      intro a ha
      let a₀ : Fin d := ⟨a.val - 1, by have := a.isLt; omega⟩
      have h := right_prev a (by omega)
      change (right a).val = (right a₀).val + 1 at h
      have e := ih a₀ (show a.val - 1 = k by omega)
      omega
  let last : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
  have last_after : afterCap w last = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    apply Finset.sup_le
    intro j hj
    have h : n - 1 < j.val := (Finset.mem_filter.mp hj).2
    have := j.isLt
    omega
  have last_depth : capDepth w last = 0 := by simp [capDepth, last_after]
  have hlast (j : Fin n) : j ≤ last := show j.val ≤ n - 1 by have := j.isLt; omega
  obtain ⟨a, ha⟩ | ⟨k, hk⟩ := located last (by rw [last_depth]; exact hd)
  · exact ((hLlt a).not_ge (ha.symm ▸ (hRgt zero).le.trans (hlast (right zero)))).elim
  have hrEnd := suffix k.val k rfl
  rw [hk] at hrEnd
  change n - 1 = _ at hrEnd
  have hend := suffix (d - 1) ⟨d - 1, by omega⟩ rfl
  have hiEnd := (right ⟨d - 1, by omega⟩).isLt
  have hrStart : (right zero).val = n - d := by have := k.isLt; omega
  funext j
  by_cases hj : j.val < d + 1
  · rw [ridgeWord, ite_eq_left hj]
    exact left_ramp j.val j rfl (show j.val ≤ peak.val by omega)
  · rw [ridgeWord, ite_eq_right hj]
    by_cases hs : n - d ≤ j.val
    · let a : Fin d := ⟨j.val - (n - d), by have := j.isLt; omega⟩
      have eh := suffix a.val a rfl
      have e : right a = j := by
        apply Fin.ext
        change (right a).val = (right zero).val + (j.val - (n - d)) at eh
        have := j.isLt
        omega
      have hjw := hRw a
      rw [e] at hjw
      dsimp only [a] at hjw
      have := j.isLt
      omega
    · have hl (a : Fin (d + 1)) : left a ≠ j := by
        intro h
        have hle : (left a).val ≤ peak.val := left_le a
        rw [h] at hle
        omega
      have hr (a : Fin d) : right a ≠ j := by
        intro h
        have hh := suffix a.val a rfl
        rw [h] at hh
        omega
      rw [gap_one j hl hr]
      omega

-- The obligatory record columns on either side of a deepest valley. Any loss beyond
-- those records bounds the deficit at each remaining column.
private structure RidgeFrame {n : ℕ} (w : Fin n → ℕ) (d loss : ℕ) where
  pivot : Fin n
  left : Fin (d + 1) → Fin n
  right : Fin d → Fin n
  pivot_one : w pivot = 1
  left_lt : ∀ a, left a < pivot
  right_gt : ∀ a, pivot < right a
  left_val : ∀ a, w (left a) = a.val + 1
  right_val : ∀ a, w (right a) = a.val + 2
  left_pre : ∀ a j, j < left a → w j < a.val + 1
  right_pre : ∀ a j, pivot ≤ j → j < right a → w j < a.val + 2
  depth_le : ∀ j, capDepth w j ≤ d
  deficit : ∀ j, (∀ a, left a ≠ j) → (∀ a, right a ≠ j) → d - capDepth w j ≤ loss

-- Count the depth deficit at the first records to the left and on the first ascent
-- to the water level on the right of a column of maximum depth.
private theorem depth_budget_frame {n : ℕ} (w : Fin n → ℕ)
    (hw : w ∈ catalanWords n) :
    ∃ D : ℕ, 2 * wordCapacity w + 3 * D ^ 2 + 3 * D ≤ 2 * n * D ∧
      (∀ loss < D, 2 * n * D ≤ 2 * (wordCapacity w + loss) + 3 * D ^ 2 + 3 * D →
        Nonempty (RidgeFrame w D loss)) := by
  classical
  let D := (Finset.univ : Finset (Fin n)).sup (capDepth w)
  have hD (i : Fin n) : capDepth w i ≤ D := Finset.le_sup (Finset.mem_univ i)
  refine ⟨D, ?_⟩
  by_cases h0 : D = 0
  · have hc : wordCapacity w = 0 := by
      unfold wordCapacity
      exact Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (by simpa only [h0] using hD i)
    simp [h0, hc]
  have hDpos : 0 < D := Nat.pos_of_ne_zero h0
  have hnonempty {s : Finset (Fin n)} {f : Fin n → ℕ} (hs : 0 < s.sup f) : s.Nonempty := by
    by_contra he
    simp [Finset.not_nonempty_iff_eq_empty.mp he] at hs
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ (hnonempty hDpos) (capDepth w)
  let H := min (beforeCap w i) (afterCap w i)
  have hi' : D = H - w i := hi
  have hH : H = w i + D := by omega
  obtain ⟨hpos, _, hstep⟩ := (mem_catalanWords_iff w).mp hw
  have hHD : D + 1 ≤ H := by have := hpos i; omega
  have hHl : H ≤ beforeCap w i := min_le_left _ _
  have hHr : H ≤ afterCap w i := min_le_right _ _
  obtain ⟨l, hli, hlw⟩ := Finset.exists_mem_eq_sup _
    (hnonempty (lt_of_lt_of_le (by omega : 0 < H) hHl)) w
  obtain ⟨r, hir, hrw⟩ := Finset.exists_mem_eq_sup _
    (hnonempty (lt_of_lt_of_le (by omega : 0 < H) hHr)) w
  have hli' : l < i := (Finset.mem_filter.mp hli).2
  have hir' : i < r := (Finset.mem_filter.mp hir).2
  have hlval : H ≤ w l := hlw ▸ hHl
  have hrval : H ≤ w r := hrw ▸ hHr
  have leftWitness (k : Fin H) :
      ∃ j : Fin n, j ≤ l ∧ w j = k.val + 1 ∧ ∀ p : Fin n, p < j → w p < k.val + 1 :=
    first_record w hw l (by omega) (by have := k.isLt; omega)
  have rightWitness (k : Fin D) :
      ∃ j : Fin n, i < j ∧ w j = w i + k.val + 1 ∧
        ∀ p : Fin n, i ≤ p → p < j → w p < w i + k.val + 1 :=
    first_crossing w hstep i _ (by omega) ⟨r, hir'.le, by have := k.isLt; omega⟩
  choose left hLle hLw hLpre using leftWitness
  choose right hRgt hRw hRpre using rightWitness
  have hLinj : Function.Injective left := by
    intro a b e
    apply Fin.ext
    have ha := hLw a
    rw [e, hLw b] at ha
    omega
  have hRinj : Function.Injective right := by
    intro a b e
    apply Fin.ext
    have ha := hRw a
    rw [e, hRw b] at ha
    omega
  let L := (Finset.univ : Finset (Fin H)).image left
  let R := (Finset.univ : Finset (Fin D)).image right
  have hd : Disjoint L R := Finset.disjoint_left.mpr fun _ hjL hjR => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hjL
    obtain ⟨c, _, e⟩ := Finset.mem_image.mp hjR
    have hp : left a < i := (hLle a).trans_lt hli'
    rw [← e] at hp
    exact (not_lt_of_ge (hRgt c).le) hp
  let deficit (j : Fin n) := D - capDepth w j
  have hLeft (k : Fin H) : deficit (left k) = D := by
    have hz := record_depth_zero w (left k) (fun p hp => (hLpre k p hp).trans_eq (hLw k).symm)
    simp only [deficit, hz, Nat.sub_zero]
  have hRight (k : Fin D) : k.val + 1 ≤ deficit (right k) := by
    have hk := k.isLt
    have hcross := depth_le_on_crossing w (hRgt k) (hRw k)
      (show w i + k.val + 1 ≤ H by omega) (hRpre k)
    change capDepth w (right k) ≤ H - (w i + k.val + 1) at hcross
    change k.val + 1 ≤ D - capDepth w (right k)
    omega
  have hLSum : ∑ j ∈ L, deficit j = H * D := by
    dsimp only [L]
    rw [Finset.sum_image hLinj.injOn]
    calc
      _ = ∑ _ : Fin H, D := Finset.sum_congr rfl fun k _ => hLeft k
      _ = _ := by simp
  have hRSum : (∑ k : Fin D, (k.val + 1)) ≤ ∑ j ∈ R, deficit j := by
    dsimp only [R]
    rw [Finset.sum_image hRinj.injOn]
    exact Finset.sum_le_sum fun k _ => hRight k
  have hSum : H * D + (∑ k : Fin D, (k.val + 1)) ≤ ∑ j : Fin n, deficit j := by
    calc
      _ ≤ (∑ j ∈ L, deficit j) + ∑ j ∈ R, deficit j := hLSum ▸ Nat.add_le_add_left hRSum _
      _ = ∑ j ∈ L ∪ R, deficit j := (Finset.sum_union hd).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcap : wordCapacity w + ∑ j : Fin n, deficit j = n * D := by
    unfold wordCapacity
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, D := Finset.sum_congr rfl fun j _ => by
        change capDepth w j + (D - capDepth w j) = D
        have := hD j
        omega
      _ = _ := by simp
  have hdouble : 2 * (∑ k : Fin D, (k.val + 1)) = D * (D + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) D, twice_sum_succ_range]
  have hmul := Nat.mul_le_mul_right D hHD
  refine ⟨by nlinarith only [hcap, hSum, hdouble, hmul], ?_⟩
  intro loss hsmall heq
  have hH_eq : H = D + 1 := by
    have hv : H * D ≤ (D + 1) * D + loss := by
      nlinarith only [heq, hcap, hSum, hdouble]
    by_contra hn
    have hlt : D + 1 < H := lt_of_le_of_ne hHD (Ne.symm hn)
    have hmul' := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hlt)
    nlinarith only [hmul', hv, hsmall]
  have hi_one : w i = 1 := by omega
  have hgap (j : Fin n) (hl : ∀ a, left a ≠ j) (hr : ∀ a, right a ≠ j) :
      D - capDepth w j ≤ loss := by
    have hj : j ∉ L ∪ R := by
      rw [Finset.mem_union]
      rintro (h | h)
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
        exact hl a ha
      · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
        exact hr a ha
    have hs : ∑ k ∈ insert j (L ∪ R), deficit k ≤ ∑ k : Fin n, deficit k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hj, Finset.sum_union hd, hLSum] at hs
    change deficit j ≤ loss
    nlinarith only [hs, heq, hcap, hRSum, hdouble, hmul]
  let left' (a : Fin (D + 1)) := left ⟨a.val, by rw [hH_eq]; exact a.isLt⟩
  refine ⟨⟨i, left', right, hi_one, (fun a => (hLle _).trans_lt hli'), hRgt, (fun a => hLw _),
    (fun a => by rw [hRw, hi_one]; omega), (fun a j hj => hLpre _ j hj),
    (fun a j hij hj => by have h := hRpre a j hij hj; rw [hi_one] at h; omega), hD, ?_⟩⟩
  intro j hl hr
  exact hgap j (fun a => hl ⟨a.val, by rw [← hH_eq]; exact a.isLt⟩) hr

private theorem capacity_depth_budget_with_shape {n : ℕ} (w : Fin n → ℕ)
    (hw : w ∈ catalanWords n) :
    ∃ D : ℕ, 2 * wordCapacity w + 3 * D ^ 2 + 3 * D ≤ 2 * n * D ∧
      (0 < D → 2 * wordCapacity w + 3 * D ^ 2 + 3 * D = 2 * n * D → w = ridgeWord D) := by
  obtain ⟨d, bound, shape⟩ := depth_budget_frame w hw
  refine ⟨d, bound, fun hd eqn => ?_⟩
  obtain ⟨f⟩ := shape 0 hd (by omega)
  apply ridgeWord_of_depth_deficits w hw f.pivot hd f.left f.right f.left_lt f.right_gt
    f.left_val f.right_val f.left_pre f.right_pre
  intro j hl hr
  exact le_antisymm (f.depth_le j) (by have := f.deficit j hl hr; omega)

private theorem capacity_depth_budget {n : ℕ} (w : Fin n → ℕ) (hw : w ∈ catalanWords n) :
    ∃ D : ℕ, 2 * wordCapacity w + 3 * D ^ 2 + 3 * D ≤ 2 * n * D := by
  obtain ⟨d, h, _⟩ := capacity_depth_budget_with_shape w hw
  exact ⟨d, h⟩

/-- For integers $x$ and $a$ with $-3 \le a \le 3$, the product $x (3x - a)$ is nonnegative. -/
private theorem mul_three_mul_sub_nonneg (x : ℤ) {a : ℤ} (hlo : -3 ≤ a) (hhi : a ≤ 3) :
    0 ≤ x * (3 * x - a) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  · simp [h]
  · exact mul_nonneg h.le (by omega)

-- The maximizing integer depth is a nearest integer to (2n - 3) / 6.
private theorem capacity_peak_budget {n e : ℕ} (w : Fin n → ℕ) (hw : w ∈ catalanWords n)
    (hlo : (-3 : ℤ) ≤ 2 * (n : ℤ) - 3 - 6 * (e : ℤ))
    (hhi : 2 * (n : ℤ) - 3 - 6 * (e : ℤ) ≤ 3) :
    2 * wordCapacity w + 3 * e ^ 2 + 3 * e ≤ 2 * n * e := by
  obtain ⟨d, hd⟩ := capacity_depth_budget w hw
  let x : ℤ := (d : ℤ) - (e : ℤ)
  let a : ℤ := 2 * (n : ℤ) - 3 - 6 * (e : ℤ)
  have hx : 0 ≤ x * (3 * x - a) := mul_three_mul_sub_nonneg x hlo hhi
  have hd' : 2 * (wordCapacity w : ℤ) + 3 * (d : ℤ) ^ 2 + 3 * (d : ℤ) ≤
      2 * (n : ℤ) * (d : ℤ) := by exact_mod_cast hd
  have hc : 2 * (wordCapacity w : ℤ) + 3 * (e : ℤ) ^ 2 + 3 * (e : ℤ) ≤
      2 * (n : ℤ) * (e : ℤ) := by
    dsimp [x, a] at hx
    nlinarith only [hd', hx]
  exact_mod_cast hc


private theorem ridgeWord_le {n : ℕ} (d : ℕ) (i : Fin n) : ridgeWord d i ≤ d + 1 := by
  unfold ridgeWord
  split <;> have := i.isLt <;> omega

private theorem ridgeWord_mem {n : ℕ} (d : ℕ) : ridgeWord (n := n) d ∈ catalanWords n := by
  refine (mem_catalanWords_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro i
    unfold ridgeWord
    split <;> omega
  · intro i hi
    simp [ridgeWord, hi]
  · intro i j e
    unfold ridgeWord
    split <;> split <;> omega

private theorem ridgeWord_depth {n d : ℕ} (hn : 2 * (d + 1) ≤ n) (i : Fin n) :
    min ((Finset.univ.filter (· < i)).sup (ridgeWord d))
          ((Finset.univ.filter (i < ·)).sup (ridgeWord d)) - ridgeWord d i =
      if i.val < d + 1 then 0 else d - (i.val - (n - d - 1)) := by
  let w := ridgeWord (n := n) d
  by_cases hi : i.val < d + 1
  · rw [ite_eq_left hi]
    apply Nat.sub_eq_zero_of_le ((min_le_left _ _).trans _)
    refine Finset.sup_le fun j hj => ?_
    have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
    simp only [ridgeWord, ite_eq_left hi, ite_eq_left (hji.trans hi)]
    omega
  · rw [ite_eq_right hi]
    let peak : Fin n := ⟨d, by omega⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have hp : w peak = d + 1 := by
      change (if d < d + 1 then d + 1 else 1 + (d - (n - d - 1))) = d + 1
      rw [ite_eq_left (by omega)]
    have hl : w last = d + 1 := by
      change (if n - 1 < d + 1 then n - 1 + 1 else 1 + (n - 1 - (n - d - 1))) = d + 1
      rw [ite_eq_right (by omega)]
      omega
    have hpi : peak < i := show d < i.val by omega
    by_cases hil : i.val < n - 1
    · have hi' : i < last := hil
      have h₁ : (Finset.univ.filter (· < i)).sup w = d + 1 :=
        le_antisymm (Finset.sup_le fun j _ => ridgeWord_le d j)
          (hp ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ peak, hpi⟩))
      have h₂ : (Finset.univ.filter (i < ·)).sup w = d + 1 :=
        le_antisymm (Finset.sup_le fun j _ => ridgeWord_le d j)
          (hl ▸ Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ last, hi'⟩))
      change min ((Finset.univ.filter (· < i)).sup w) ((Finset.univ.filter (i < ·)).sup w) -
        w i = _
      rw [h₁, h₂, min_self]
      dsimp only [w, ridgeWord]
      rw [ite_eq_right hi]
      omega
    · have he : i.val = n - 1 := by have := i.isLt; omega
      have hright : (Finset.univ.filter (i < ·)).sup w ≤ 0 := Finset.sup_le fun j hj => by
        have hji : i.val < j.val := (Finset.mem_filter.mp hj).2
        have := j.isLt
        omega
      have hrhs : d - (i.val - (n - d - 1)) = 0 := by omega
      rw [hrhs]
      exact Nat.sub_eq_zero_of_le ((min_le_right _ _).trans (hright.trans (Nat.zero_le _)))

-- The last ramp fills the deficit triangle; the constant valley contributes d per column.
private theorem ridgeWord_capacity {n d : ℕ} (hn : 2 * (d + 1) ≤ n) :
    2 * wordCapacity (ridgeWord (n := n) d) + 3 * d ^ 2 + 3 * d = 2 * n * d := by
  let k := n - (d + 1) - (d + 1)
  have he : n = d + 1 + k + (d + 1) := by dsimp [k]; omega
  let f (j : ℕ) := if j < d + 1 then 0 else d - (j - (n - d - 1))
  have hcap : wordCapacity (ridgeWord (n := n) d) = ∑ j ∈ Finset.range n, f j := by
    unfold wordCapacity
    rw [← Fin.sum_univ_eq_sum_range f n]
    exact Finset.sum_congr rfl fun i _ => ridgeWord_depth hn i
  have hsplit := congrArg (fun N => ∑ j ∈ Finset.range N, f j) he
  rw [hcap, hsplit, Finset.sum_range_add f (d + 1 + k) (d + 1),
    Finset.sum_range_add f (d + 1) k]
  have hfirst : (∑ j ∈ Finset.range (d + 1), f j) = 0 := by
    exact Finset.sum_eq_zero fun j hj => ite_eq_left (Finset.mem_range.mp hj)
  have hflat : (∑ j ∈ Finset.range k, f (d + 1 + j)) = k * d := by
    calc
      _ = ∑ _ ∈ Finset.range k, d := Finset.sum_congr rfl fun j hj => by
        have hj' := Finset.mem_range.mp hj
        dsimp only [f]
        rw [ite_eq_right (by omega)]
        omega
      _ = _ := by simp
  have hend : (∑ j ∈ Finset.range (d + 1), f (d + 1 + k + j)) =
      ∑ j ∈ Finset.range (d + 1), j := by
    calc
      _ = ∑ j ∈ Finset.range (d + 1), (d - j) := Finset.sum_congr rfl fun j _ => by
        dsimp only [f]
        rw [ite_eq_right (by omega)]
        omega
      _ = _ := by
        have h := Finset.sum_range_reflect (fun j : ℕ => j) (d + 1)
        simpa only [Nat.add_sub_cancel] using h
  rw [hfirst, hflat, hend, zero_add]
  have htri := Finset.sum_range_id_mul_two (d + 1)
  rw [Nat.add_sub_cancel] at htri
  nlinarith only [he, htri]


private theorem capacity_dist_degree_le {n v : ℕ}
    (h : ∀ w ∈ catalanWords n, wordCapacity w ≤ v) :
    (capacityDist (catalanWords n)).natDegree ≤ v := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [capacityDist, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun w hw => by
    rw [Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_gt ((h w hw).trans_lt hj))]

private theorem capacity_dist_degree_at_peak {n d v : ℕ}
    (hlen : 2 * (d + 1) ≤ n)
    (hlo : (-3 : ℤ) ≤ 2 * (n : ℤ) - 3 - 6 * (d : ℤ))
    (hhi : 2 * (n : ℤ) - 3 - 6 * (d : ℤ) ≤ 3)
    (hv : 2 * v + 3 * d ^ 2 + 3 * d = 2 * n * d) :
    (capacityDist (catalanWords n)).natDegree = v := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply capacity_dist_degree_le
    intro w hw
    have h := capacity_peak_budget w hw hlo hhi
    omega
  · apply ne_of_gt
    rw [capacityDist, Polynomial.finsetSum_coeff]
    apply Finset.sum_pos'
    · intro w _
      rw [Polynomial.coeff_X_pow]
      split <;> omega
    · refine ⟨ridgeWord d, ridgeWord_mem d, ?_⟩
      have he := ridgeWord_capacity hlen
      have h : wordCapacity (ridgeWord (n := n) d) = v := by omega
      rw [Polynomial.coeff_X_pow, h]
      norm_num

private theorem capacity_dist_degree_small (n : ℕ) (hn : n ≤ 2) :
    (capacityDist (catalanWords n)).natDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply capacity_dist_degree_le
  intro w hw
  have h := capacity_peak_budget (e := 0) w hw (by omega) (by omega)
  simpa using h

/-- **Maximum capacity of Catalan words.** For every natural number $m$, the degree of the capacity
distribution $\sum_{w \in \mathcal{A}_n} q^{\operatorname{cap}(w)}$ of the set $\mathcal{A}_n$ of
Catalan words of length $n$, that is, the largest capacity of a Catalan word of length $n$, is
$3\binom{m}{2}$ for $n = 3m$, $m(3m-1)/2$ for $n = 3m + 1$ and $m(3m+1)/2$ for $n = 3m + 2$. The
case $m = 0$ is included.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 2 (`integers-2025-A5-thm-2`). -/
public theorem catalanWords_capacity_natDegree (m : ℕ) :
    (capacityDist (catalanWords (3 * m))).natDegree = 3 * m.choose 2 ∧
      (capacityDist (catalanWords (3 * m + 1))).natDegree = m * (3 * m - 1) / 2 ∧
        (capacityDist (catalanWords (3 * m + 2))).natDegree = m * (3 * m + 1) / 2 := by
  by_cases hm : m = 0
  · subst m
    exact ⟨capacity_dist_degree_small 0 (by omega), capacity_dist_degree_small 1 (by omega),
      capacity_dist_degree_small 2 (by omega)⟩
  refine ⟨?_, ?_, ?_⟩
  · let d := m - 1
    have hd : m = d + 1 := by dsimp [d]; omega
    have hcast : (m : ℤ) = (d : ℤ) + 1 := by exact_mod_cast hd
    apply capacity_dist_degree_at_peak (d := d) (by omega) (by push_cast; omega)
      (by push_cast; omega)
    have h := Finset.sum_range_id_mul_two m
    rw [Finset.sum_range_id, ← Nat.choose_two_right] at h
    change m.choose 2 * 2 = m * d at h
    have p : 3 * m * d = 3 * d ^ 2 + 3 * d := by rw [hd]; ring
    nlinarith only [h, p]
  · apply capacity_dist_degree_at_peak (d := m) (by omega) (by push_cast; omega)
      (by push_cast; omega)
    have e : 3 * m - 1 + 1 = 3 * m := by omega
    have g := congrArg (fun x => m * x) e
    change m * (3 * m - 1 + 1) = m * (3 * m) at g
    rw [Nat.mul_add, Nat.mul_one] at g
    have hp : (m * (3 * m - 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
      · simp [h]
      · have h' : (3 * m - 1) % 2 = 0 := by omega
        simp [h']
    have h := Nat.mod_add_div (m * (3 * m - 1)) 2
    rw [hp, zero_add] at h
    nlinarith only [h, g]
  · apply capacity_dist_degree_at_peak (d := m) (by omega) (by push_cast; omega)
      (by push_cast; omega)
    have hp : (m * (3 * m + 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
      · simp [h]
      · have h' : (3 * m + 1) % 2 = 0 := by omega
        simp [h']
    have h := Nat.mod_add_div (m * (3 * m + 1)) 2
    rw [hp, zero_add] at h
    nlinarith only [h]

private theorem capacity_maximizer_ridge {n e v : ℕ} (he : e = n / 3) (hvpos : 0 < v)
    (hv : 2 * v + 3 * e ^ 2 + 3 * e = 2 * n * e) {w : Fin n → ℕ}
    (hw : w ∈ catalanWords n) (hc : v = wordCapacity w) :
    ∃ d, w = ridgeWord d ∧ (d = e ∨ (3 ∣ n ∧ d + 1 = e)) := by
  obtain ⟨d, hd, shape⟩ := capacity_depth_budget_with_shape w hw
  have hdpos : 0 < d := by
    by_contra! h
    have hzero : d = 0 := by omega
    simp [hzero, ← hc] at hd
    omega
  let x : ℤ := (d : ℤ) - (e : ℤ)
  let a : ℤ := 2 * (n : ℤ) - 3 - 6 * (e : ℤ)
  have hnonneg : 0 ≤ x * (3 * x - a) :=
    mul_three_mul_sub_nonneg x (by dsimp [a]; omega) (by dsimp [a]; omega)
  have hd' : 2 * (v : ℤ) + 3 * (d : ℤ) ^ 2 + 3 * (d : ℤ) ≤ 2 * (n : ℤ) * (d : ℤ) := by
    rw [hc]
    exact_mod_cast hd
  have hv' : 2 * (v : ℤ) + 3 * (e : ℤ) ^ 2 + 3 * (e : ℤ) = 2 * (n : ℤ) * (e : ℤ) := by
    exact_mod_cast hv
  have hz : x * (3 * x - a) = 0 := by
    apply le_antisymm _ hnonneg
    dsimp [x, a]
    nlinarith only [hd', hv']
  have hsat : 2 * (v : ℤ) + 3 * (d : ℤ) ^ 2 + 3 * (d : ℤ) = 2 * (n : ℤ) * (d : ℤ) := by
    dsimp [x, a] at hz
    nlinarith only [hz, hv']
  refine ⟨d, shape hdpos (by rw [← hc]; exact_mod_cast hsat), ?_⟩
  rcases mul_eq_zero.mp hz with h | h
  · left
    dsimp [x] at h
    omega
  · right
    dsimp [x, a] at h
    have hm : n % 3 = 0 := by omega
    exact ⟨Nat.dvd_iff_mod_eq_zero.mpr hm, by omega⟩

private theorem capacityDist_coeff_eq_card {n : ℕ} (S : Finset (Fin n → ℕ)) (k : ℕ) :
    (capacityDist S).coeff k = ((S.filter fun w => k = wordCapacity w).card : ℤ) := by
  rw [capacityDist, Polynomial.finsetSum_coeff, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun w _ => by rw [Polynomial.coeff_X_pow]

/-- **Number of Catalan words of maximum capacity.** For every $n \ge 4$, let $\mathcal{A}_n$ be
the set of Catalan words of length $n$. The leading coefficient of the capacity distribution
$\sum_{w \in \mathcal{A}_n} q^{\operatorname{cap}(w)}$ is $2$ if $3$ divides $n$ and $1$
otherwise; equivalently, exactly two Catalan words of length $n$ have the largest capacity when
$3 \mid n$, and exactly one does otherwise.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Corollary 4 (`integers-2025-A5-cor-4`). -/
public theorem catalanWords_capacity_leadingCoeff (n : ℕ) (hn : 4 ≤ n) :
    (capacityDist (catalanWords n)).leadingCoeff = if 3 ∣ n then 2 else 1 := by
  classical
  let e := n / 3
  have he : 0 < e := by dsimp [e]; omega
  have hlen : 2 * (e + 1) ≤ n := by dsimp [e]; omega
  let v := wordCapacity (ridgeWord (n := n) e)
  have hv : 2 * v + 3 * e ^ 2 + 3 * e = 2 * n * e := ridgeWord_capacity hlen
  have hvpos : 0 < v := by
    have hle := Nat.mul_le_mul_right e hlen
    nlinarith only [hv, hle, he]
  have hlo : (-3 : ℤ) ≤ 2 * (n : ℤ) - 3 - 6 * (e : ℤ) := by dsimp [e]; omega
  have hhi : 2 * (n : ℤ) - 3 - 6 * (e : ℤ) ≤ 3 := by dsimp [e]; omega
  have hdeg : (capacityDist (catalanWords n)).natDegree = v :=
    capacity_dist_degree_at_peak hlen hlo hhi hv
  rw [Polynomial.leadingCoeff, hdeg, capacityDist_coeff_eq_card]
  by_cases hdiv : 3 ∣ n
  · let d := e - 1
    have heq : e = d + 1 := by dsimp [d]; omega
    have hdlen : 2 * (d + 1) ≤ n := by omega
    have hmod : n % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
    have hthree : n = 3 * (d + 1) := by rw [← heq]; dsimp [e]; omega
    have ht : 2 * n * e + 3 * d ^ 2 + 3 * d = 2 * n * d + 3 * e ^ 2 + 3 * e := by
      rw [hthree, heq]
      ring
    have hcap : v = wordCapacity (ridgeWord (n := n) d) := by
      nlinarith only [hv, ht, ridgeWord_capacity hdlen]
    have hne : ridgeWord (n := n) e ≠ ridgeWord d := by
      intro h
      let j : Fin n := ⟨e, by omega⟩
      have hvj : ridgeWord e j = e + 1 := by simp [ridgeWord, j]
      have hle := ridgeWord_le d j
      rw [← h, hvj] at hle
      omega
    have hset : (catalanWords n).filter (fun w => v = wordCapacity w) =
        {ridgeWord e, ridgeWord d} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hc⟩
        obtain ⟨k, h, hk | ⟨_, hk⟩⟩ := capacity_maximizer_ridge rfl hvpos hv hw hc
        · exact Or.inl (h.trans (congrArg (ridgeWord (n := n)) hk))
        · have hkd : k = d := by omega
          exact Or.inr (hkd ▸ h)
      · rintro (rfl | rfl)
        · exact ⟨ridgeWord_mem e, rfl⟩
        · exact ⟨ridgeWord_mem d, hcap⟩
    have hnot : ridgeWord (n := n) e ∉ ({ridgeWord d} : Finset (Fin n → ℕ)) :=
      fun h => hne (Finset.mem_singleton.mp h)
    simp [hdiv, hset, Finset.card_insert_of_notMem hnot]
  · have hset : (catalanWords n).filter (fun w => v = wordCapacity w) =
        {ridgeWord e} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hc⟩
        obtain ⟨k, h, hk | ⟨hbad, _⟩⟩ := capacity_maximizer_ridge rfl hvpos hv hw hc
        · exact h.trans (congrArg (ridgeWord (n := n)) hk)
        · exact (hdiv hbad).elim
      · rintro rfl
        exact ⟨ridgeWord_mem e, rfl⟩
    simp [hdiv, hset]

end

end CatalanCapacity

section SmoothCapacity

open Polynomial

@[expose] public section

/-- **Smooth words.** For $n \ge 0$, the set $\mathcal{R}_n$ of smooth words of length $n$ consists
of the words $w = w_1 \cdots w_n$ of positive integers with $w_1 = 1$ (when $n \ge 1$) and
$|w_{i+1} - w_i| \le 1$ for $1 \le i < n$.

The letters of a smooth word of length $n$ are at most $n$, so $\mathcal{R}_n$ is finite.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 1, definition of smooth words. -/
public def smoothWords (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun w =>
    (∀ i : Fin n, i.val = 0 → w i = 1) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1 ∧ w i ≤ w j + 1

/-- **Characterization of smooth words.** For a natural number $n$, let $\mathcal{R}_n$ be the
set of smooth words of length $n$, defined as the words $w = w_1 \cdots w_n$ with letters in
$\{1, \dots, n\}$ such that $w_1 = 1$ when $n \ge 1$, and $w_{k+1} \le w_k + 1$ and
$w_k \le w_{k+1} + 1$ for $1 \le k < n$. A word $w = w_1 \cdots w_n$ of natural numbers belongs
to $\mathcal{R}_n$ if and only if $w_k \ge 1$ for every $k$, $w_1 = 1$ when $n \ge 1$, and
$w_{k+1} \le w_k + 1$ and $w_k \le w_{k+1} + 1$ for $1 \le k < n$. In particular, the bound
$w_k \le n$ on the letters is automatic.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 1, definition of smooth words. -/
public theorem mem_smoothWords_iff {n : ℕ} (w : Fin n → ℕ) :
    w ∈ smoothWords n ↔ (∀ i, 1 ≤ w i) ∧ (∀ i : Fin n, i.val = 0 → w i = 1) ∧
      ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1 ∧ w i ≤ w j + 1 := by
  simp only [smoothWords, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hb, h0, hg⟩
    exact ⟨fun i => (hb i).1, h0, hg⟩
  · rintro ⟨h1, h0, hg⟩
    -- A smooth word is a Catalan word, so its letters are at most `n`.
    have hc : w ∈ catalanWords n :=
      (mem_catalanWords_iff w).mpr ⟨h1, h0, fun i j hij => (hg i j hij).1⟩
    exact ⟨fun i => Finset.mem_Icc.mp (catalanCapacityDist_eval_zero.letter_mem_Icc hc i), h0, hg⟩

/-- **Capacity distribution of smooth words by last letter.** For $n, i \ge 0$, $r(n, i; q)$ is the
polynomial $\sum_w q^{\operatorname{cap}(w)} \in \mathbb{Z}[q]$, where $w$ runs over the smooth
words of length $n$ whose last letter is $i$ and $\operatorname{cap}(w)$ is the capacity of $w$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 3, definition of `r(n, i; q)`. -/
public noncomputable def smoothCapacityDist (n i : ℕ) : ℤ[X] :=
  capacityDist (wordsEndingIn (smoothWords n) i)

/-- **Capacity distribution of smooth words ending in their largest letter.** For $n, i \ge 0$,
$s(n, i; q)$ is the polynomial $\sum_w q^{\operatorname{cap}(w)} \in \mathbb{Z}[q]$, where $w$ runs
over the smooth words of length $n$ whose last letter is $i$ and all of whose letters are at most
$i$, and $\operatorname{cap}(w)$ is the capacity of $w$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Section 3, definition of `s(n, i; q)`. -/
public noncomputable def smoothMaxEndCapacityDist (n i : ℕ) : ℤ[X] :=
  capacityDist (wordsBoundedBy (wordsEndingIn (smoothWords n) i) i)

/-- **Smooth capacity distribution at positive length.** At length $n+1$, sum the capacity
weights over the smooth words whose letter at the last position is $i$. -/
public theorem smoothCapacityDist_succ (n i : ℕ) :
    smoothCapacityDist (n + 1) i =
      capacityDist ((smoothWords (n + 1)).filter fun w => w (Fin.last n) = i) := by
  rw [smoothCapacityDist, wordsEndingIn_succ]

/-- **Smooth capacity distribution for a final maximum at positive length.** At length $n+1$,
sum the capacity weights over the smooth words ending in $i$ with every letter at most $i$. -/
public theorem smoothMaxEndCapacityDist_succ (n i : ℕ) :
    smoothMaxEndCapacityDist (n + 1) i = capacityDist ((smoothWords (n + 1)).filter
      fun w => w (Fin.last n) = i ∧ ∀ j, w j ≤ i) := by
  rw [smoothMaxEndCapacityDist, wordsEndingIn_succ, wordsBoundedBy, filter_filter]

private theorem mem_smoothWords_succ_iff {n : ℕ} (w : Fin (n + 1) → ℕ) :
    w ∈ smoothWords (n + 1) ↔ (∀ i, 1 ≤ w i) ∧ w 0 = 1 ∧
      ∀ i : Fin n, w i.succ ≤ w i.castSucc + 1 ∧ w i.castSucc ≤ w i.succ + 1 := by
  rw [mem_smoothWords_iff]
  refine and_congr_right fun _ => and_congr ⟨fun h => h 0 rfl, fun h i hi => ?_⟩
    ⟨fun h i => h _ _ rfl, fun h i j hij => ?_⟩
  · rwa [show i = 0 from Fin.ext hi]
  · have hi : i.val < n := by omega
    have h' := h ⟨i.val, hi⟩
    rwa [show (⟨i.val, hi⟩ : Fin n).castSucc = i from Fin.ext rfl,
      show (⟨i.val, hi⟩ : Fin n).succ = j from Fin.ext (by simp [hij])] at h'

private theorem snoc_one_mem_smoothWords {n : ℕ} (w : Fin (n + 1) → ℕ) :
    Fin.snoc (α := fun _ => ℕ) w 1 ∈ smoothWords (n + 2) ↔
      w ∈ smoothWords (n + 1) ∧ w (Fin.last n) ≤ 2 := by
  have h0 : Fin.snoc (α := fun _ => ℕ) w 1 0 = w 0 := Fin.snoc_castSucc (i := 0) ..
  rw [mem_smoothWords_succ_iff, mem_smoothWords_succ_iff, h0]
  simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc,
    Fin.succ_last, le_refl, true_and, Nat.le_add_left]
  tauto

private theorem smoothEndingIn_length (n : ℕ) :
    ((smoothWords (n + 1)).filter fun w => w (Fin.last n) = n + 1) = {fun i => i.val + 1} := by
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_filter.mpr ⟨(mem_smoothWords_succ_iff _).mpr ?_, rfl⟩, ?_⟩
  · refine ⟨fun _ => Nat.succ_pos _, rfl, fun i => ⟨le_rfl, ?_⟩⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  · intro w hw
    obtain ⟨hw, hlast⟩ := mem_filter.mp hw
    obtain ⟨hpos, hfirst, hstep⟩ := (mem_smoothWords_iff w).mp hw
    have hc : w ∈ wordsEndingIn (catalanWords (n + 1)) (n + 1) := by
      rw [wordsEndingIn_succ]
      exact mem_filter.mpr ⟨(mem_catalanWords_iff w).mpr
        ⟨hpos, hfirst, fun i j hij => (hstep i j hij).1⟩, hlast⟩
    simpa only [catalanCapacityDist_boundary.wordsEndingIn_length, mem_singleton] using hc

private theorem smoothBoundedBy_one (n : ℕ) :
    ((smoothWords (n + 1)).filter fun w => w (Fin.last n) = 1 ∧ ∀ j, w j ≤ 1) =
      {fun _ => 1} := by
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_filter.mpr ⟨(mem_smoothWords_succ_iff _).mpr (by simp), rfl, fun _ => le_rfl⟩, ?_⟩
  intro w hw
  obtain ⟨hw, _, hbound⟩ := mem_filter.mp hw
  funext i
  exact le_antisymm (hbound i) (((mem_smoothWords_iff w).mp hw).1 i)

private theorem smooth_dist_succ_succ_one (n : ℕ) :
    smoothCapacityDist (n + 2) 1 = smoothCapacityDist (n + 1) 1 + smoothCapacityDist (n + 1) 2 := by
  simp only [smoothCapacityDist_succ]
  let S := (smoothWords (n + 1)).filter fun w => w (Fin.last n) ≤ 2
  let A := (smoothWords (n + 1)).filter fun w => w (Fin.last n) = 1
  let B := (smoothWords (n + 1)).filter fun w => w (Fin.last n) = 2
  have hsplit : A ∪ B = S := by
    ext w
    simp only [A, B, S, mem_union, mem_filter]
    constructor
    · rintro (⟨hw, h⟩ | ⟨hw, h⟩) <;> exact ⟨hw, by omega⟩
    · rintro ⟨hw, h⟩
      have hp := ((mem_smoothWords_iff w).mp hw).1 (Fin.last n)
      obtain h | h : w (Fin.last n) = 1 ∨ w (Fin.last n) = 2 := by omega
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun w hw hwb => by
    have ha := (mem_filter.mp hw).2
    have hb := (mem_filter.mp hwb).2
    omega
  calc
    _ = capacityDist S := by
      refine catalanCapacityDist_boundary.capacityDist_snoc_one
        (fun w hw => ((mem_smoothWords_iff w).mp (mem_filter.mp hw).1).1) (fun w => ?_)
        (fun w hw => (mem_filter.mp hw).2)
      simp [S, snoc_one_mem_smoothWords]
    _ = capacityDist A + capacityDist B := by
      rw [← hsplit]
      simp only [capacityDist_eq_sum, Finset.sum_union hdis]

/-- **Boundary values of the capacity distributions of smooth words.** For letters $i$, let
$r(n, i; q)$ be the capacity distribution of the smooth words of length $n$ ending in $i$, and
$s(n, i; q)$ that of those smooth words of length $n$ ending in $i$ whose largest letter is $i$.
For $n \ge 1$, $r(n, n; q) = s(n, n; q) = s(n, 1; q) = 1$, and if $n \ge 2$ then
$r(n, 1; q) = r(n - 1, 1; q) + r(n - 1, 2; q)$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 7 (`integers-2025-A5-lem-7`). -/
public theorem smoothCapacityDist_boundary (n : ℕ) (hn : 1 ≤ n) :
    smoothCapacityDist n n = 1 ∧ smoothMaxEndCapacityDist n n = 1 ∧
      smoothMaxEndCapacityDist n 1 = 1 ∧
        (2 ≤ n → smoothCapacityDist n 1 =
          smoothCapacityDist (n - 1) 1 + smoothCapacityDist (n - 1) 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmono : Monotone (fun i : Fin (n + 1) => i.val + 1) := fun _ _ h => Nat.succ_le_succ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smoothCapacityDist_succ, smoothEndingIn_length]
    exact catalanCapacityDist_boundary.capacityDist_singleton_of_mono hmono
  · rw [smoothMaxEndCapacityDist_succ, ← filter_filter, smoothEndingIn_length]
    have hb : ∀ i : Fin (n + 1), i.val + 1 ≤ n + 1 := fun i => i.isLt
    rw [Finset.filter_singleton, ite_eq_left hb]
    exact catalanCapacityDist_boundary.capacityDist_singleton_of_mono hmono
  · rw [smoothMaxEndCapacityDist_succ, smoothBoundedBy_one]
    exact catalanCapacityDist_boundary.capacityDist_singleton_of_mono (fun _ _ _ => le_rfl)
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one]
    exact smooth_dist_succ_succ_one m

namespace smoothCapacityDist_eval_zero

-- Encode the word by its non-horizontal steps. `stepCount s j` counts the steps before `j`.
private def steps {n : ℕ} (w : Fin (n + 1) → ℕ) : Finset (Fin n) :=
  univ.filter fun k => w k.castSucc ≠ w k.succ

private def stepCount {n : ℕ} (s : Finset (Fin n)) (j : Fin (n + 1)) : ℕ :=
  (s.filter fun k => k.val < j.val).card

private theorem stepCount_mono {n : ℕ} (s : Finset (Fin n)) : Monotone (stepCount s) := by
  intro j k hjk
  apply card_le_card
  intro x hx
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.trans_le (Fin.le_def.mp hjk)⟩

private theorem stepCount_zero {n : ℕ} (s : Finset (Fin n)) : stepCount s 0 = 0 := by
  simp [stepCount]

private theorem stepCount_last {n : ℕ} (s : Finset (Fin n)) :
    stepCount s (Fin.last n) = s.card := by
  unfold stepCount
  rw [filter_eq_self.mpr fun k _ => k.isLt]

private theorem stepCount_succ {n : ℕ} (s : Finset (Fin n)) (k : Fin n) :
    stepCount s k.succ = stepCount s k.castSucc + if k ∈ s then 1 else 0 := by
  unfold stepCount
  by_cases hk : k ∈ s
  · have heq : (s.filter fun x => x.val < k.succ.val) =
        insert k (s.filter fun x => x.val < k.castSucc.val) := by
      ext x
      simp only [mem_filter, mem_insert, Fin.val_succ, Fin.val_castSucc]
      have hle : x.val < k.val + 1 ↔ x.val < k.val ∨ x = k := by
        rw [Fin.ext_iff]
        omega
      rw [hle]
      constructor
      · rintro ⟨hx, hxlt | rfl⟩
        · exact Or.inr ⟨hx, hxlt⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hx, hxlt⟩)
        · exact ⟨hk, Or.inr rfl⟩
        · exact ⟨hx, Or.inl hxlt⟩
    rw [heq, card_insert_of_notMem (by simp), ite_eq_left hk]
  · have heq : (s.filter fun x => x.val < k.succ.val) =
        s.filter fun x => x.val < k.castSucc.val := by
      refine filter_congr fun x hx => ?_
      have hne : x.val ≠ k.val := fun h => hk (Fin.ext h ▸ hx)
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [heq, ite_eq_right hk, add_zero]

-- From the number of non-horizontal steps so far, either count up from 1 or down to `i`.
private def wordOfSteps {n : ℕ} (i : ℕ) (s : Finset (Fin n)) (j : Fin (n + 1)) : ℕ :=
  min (stepCount s j + 1) (i + (s.card - stepCount s j))

private theorem mem_smoothWords_last_filter {n i : ℕ} {w : Fin (n + 1) → ℕ} :
    w ∈ (wordsEndingIn (smoothWords (n + 1)) i).filter (fun w => wordCapacity w = 0) ↔
      w ∈ smoothWords (n + 1) ∧ w (Fin.last n) = i ∧ wordCapacity w = 0 := by
  rw [wordsEndingIn_succ]
  simp only [mem_filter, and_assoc]

-- A maximum splits a zero-capacity word into a weakly increasing and a weakly decreasing part.
private theorem from_word {n i : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ smoothWords (n + 1))
    (hlast : w (Fin.last n) = i) (hz : wordCapacity w = 0) :
    i - 1 ≤ (steps w).card ∧ (steps w).card % 2 = (i - 1) % 2 ∧ wordOfSteps i (steps w) = w := by
  have hv := (wordCapacity_eq_zero_iff w).mp hz
  obtain ⟨p, _, hp⟩ := exists_max_image univ w
    (univ_nonempty : (univ : Finset (Fin (n + 1))).Nonempty)
  have hpeak (j : Fin (n + 1)) : w j ≤ w p := hp j (mem_univ j)
  have hinc (j k : Fin (n + 1)) (hjk : j ≤ k) (hkp : k ≤ p) : w j ≤ w k := by
    rcases hjk.lt_or_eq with hjk | rfl
    · rcases hkp.lt_or_eq with hkp | rfl
      · rcases hv k with h | h
        · exact h j hjk
        · exact (hpeak j).trans (h p hkp)
      · exact hpeak j
    · exact le_rfl
  have hdec (j k : Fin (n + 1)) (hpj : p ≤ j) (hjk : j ≤ k) : w k ≤ w j := by
    rcases hjk.lt_or_eq with hjk | rfl
    · rcases hpj.lt_or_eq with hpj | rfl
      · rcases hv j with h | h
        · exact (hpeak k).trans (h p hpj)
        · exact h k hjk
      · exact hpeak k
    · exact le_rfl
  obtain ⟨hpositive, hfirst, hsmooth⟩ := (mem_smoothWords_iff w).mp hw
  have hadj (k : Fin n) := hsmooth k.castSucc k.succ rfl
  have hstep (k : Fin n) : k ∈ steps w ↔ w k.castSucc ≠ w k.succ := by
    simp [steps]
  have hup (j : Fin (n + 1)) (hj : j ≤ p) : w j = stepCount (steps w) j + 1 := by
    induction j using Fin.induction with
    | zero => rw [hfirst 0 rfl, stepCount_zero]
    | succ k ih =>
      have hle : k.castSucc ≤ k.succ := Fin.le_def.mpr (by simp)
      have hwle := hinc _ _ hle hj
      have hi := ih (hle.trans hj)
      obtain ⟨ha, _⟩ := hadj k
      have hc := stepCount_succ (steps w) k
      by_cases h : k ∈ steps w
      · rw [ite_eq_left h] at hc
        have := (hstep k).mp h
        omega
      · rw [ite_eq_right h] at hc
        have heq : w k.castSucc = w k.succ := by simpa [hstep] using h
        omega
  have hdown (j : Fin (n + 1)) (hj : p ≤ j) :
      w j + stepCount (steps w) j = w p + stepCount (steps w) p := by
    induction j using Fin.induction with
    | zero =>
      have hp0 : p = 0 := le_antisymm hj (Fin.zero_le p)
      rw [hp0]
    | succ k ih =>
      rcases hj.lt_or_eq with hj | rfl
      · have hj' : p ≤ k.castSucc := Fin.le_def.mpr (by
          have := Fin.lt_def.mp hj
          simpa using this)
        have hle : k.castSucc ≤ k.succ := Fin.le_def.mpr (by simp)
        have hwle := hdec _ _ hj' hle
        have hi := ih hj'
        obtain ⟨_, ha⟩ := hadj k
        have hc := stepCount_succ (steps w) k
        by_cases h : k ∈ steps w
        · rw [ite_eq_left h] at hc
          have := (hstep k).mp h
          omega
        · rw [ite_eq_right h] at hc
          have heq : w k.castSucc = w k.succ := by simpa [hstep] using h
          omega
      · rfl
  have htotal := hdown (Fin.last n) (Fin.le_last p)
  rw [hlast, stepCount_last] at htotal
  have hpup := hup p le_rfl
  have hbound (j : Fin (n + 1)) : stepCount (steps w) j ≤ (steps w).card := by
    simpa only [stepCount_last] using stepCount_mono (steps w) (Fin.le_last j)
  have hi : 1 ≤ i := hlast ▸ hpositive (Fin.last n)
  refine ⟨by have := hbound p; omega, by omega, ?_⟩
  funext j
  have := hbound j
  unfold wordOfSteps
  rcases le_total j p with hj | hj
  · have hc := stepCount_mono (steps w) hj
    have hu := hup j hj
    omega
  · have hc := stepCount_mono (steps w) hj
    have hd := hdown j hj
    omega

private theorem from_steps {n i : ℕ} (s : Finset (Fin n)) (hi : 1 ≤ i)
    (hle : i - 1 ≤ s.card) (hpar : s.card % 2 = (i - 1) % 2) :
    wordOfSteps i s ∈ smoothWords (n + 1) ∧ wordOfSteps i s (Fin.last n) = i ∧
      wordCapacity (wordOfSteps i s) = 0 ∧ steps (wordOfSteps i s) = s := by
  have hbound (j : Fin (n + 1)) : stepCount s j ≤ s.card := by
    simpa only [stepCount_last] using stepCount_mono s (Fin.le_last j)
  have hadj (k : Fin n) : wordOfSteps i s k.succ ≤ wordOfSteps i s k.castSucc + 1 ∧
      wordOfSteps i s k.castSucc ≤ wordOfSteps i s k.succ + 1 := by
    unfold wordOfSteps
    have h := stepCount_succ s k
    split at h <;> omega
  refine ⟨(mem_smoothWords_iff _).mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    unfold wordOfSteps
    omega
  · intro j hj
    rw [show j = 0 from Fin.ext hj, wordOfSteps, stepCount_zero]
    omega
  · intro j k hjk
    have hj : j.val < n := by omega
    have ha := hadj ⟨j.val, hj⟩
    rwa [show (⟨j.val, hj⟩ : Fin n).castSucc = j from Fin.ext rfl,
      show (⟨j.val, hj⟩ : Fin n).succ = k from Fin.ext hjk.symm] at ha
  · rw [wordOfSteps, stepCount_last]
    omega
  · rw [wordCapacity_eq_zero_iff]
    intro j
    unfold wordOfSteps
    by_cases h : stepCount s j + 1 ≤ i + (s.card - stepCount s j)
    · left
      intro k hk
      have hc := stepCount_mono s hk.le
      omega
    · right
      intro k hk
      have hc := stepCount_mono s hk.le
      omega
  · apply Finset.ext
    intro k
    rw [steps]
    simp only [mem_filter, mem_univ, true_and]
    have hc := stepCount_succ s k
    by_cases hk : k ∈ s
    · have h₁ := hbound k.castSucc
      have h₂ := hbound k.succ
      rw [ite_eq_left hk] at hc
      rw [iff_true_intro hk, iff_true]
      -- The two branches meet at an integer step count, by the parity condition.
      unfold wordOfSteps
      by_cases hup : stepCount s k.succ + 1 ≤ i + (s.card - stepCount s k.succ)
      · have hup' : stepCount s k.castSucc + 1 ≤ i + (s.card - stepCount s k.castSucc) := by
          omega
        rw [min_eq_left hup, min_eq_left hup']
        omega
      · have hdown : i + (s.card - stepCount s k.castSucc) ≤ stepCount s k.castSucc + 1 := by
          omega
        rw [min_eq_right hdown, min_eq_right (le_of_not_ge hup)]
        omega
    · rw [ite_eq_right hk, add_zero] at hc
      simp [wordOfSteps, hc, hk]

private def eligibleSteps (n i : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter fun s => i - 1 ≤ s.card ∧ s.card % 2 = (i - 1) % 2

private theorem card_eq_card_eligibleSteps (n i : ℕ) (hi : 1 ≤ i) :
    ((wordsEndingIn (smoothWords (n + 1)) i).filter (fun w => wordCapacity w = 0)).card =
      (eligibleSteps n i).card := by
  have hmem (s : Finset (Fin n)) : s ∈ eligibleSteps n i ↔
      i - 1 ≤ s.card ∧ s.card % 2 = (i - 1) % 2 := by
    simp [eligibleSteps]
  apply Finset.card_nbij' steps (wordOfSteps i)
  · intro w hw
    obtain ⟨hw, hlast, hz⟩ := mem_smoothWords_last_filter.mp hw
    obtain ⟨hle, hpar, _⟩ := from_word hw hlast hz
    exact (hmem _).mpr ⟨hle, hpar⟩
  · intro s hs
    obtain ⟨hle, hpar⟩ := (hmem _).mp hs
    obtain ⟨hw, hlast, hz, _⟩ := from_steps s hi hle hpar
    exact mem_smoothWords_last_filter.mpr ⟨hw, hlast, hz⟩
  · intro w hw
    obtain ⟨hw, hlast, hz⟩ := mem_smoothWords_last_filter.mp hw
    exact (from_word hw hlast hz).2.2
  · intro s hs
    obtain ⟨hle, hpar⟩ := (hmem _).mp hs
    exact (from_steps s hi hle hpar).2.2.2

private theorem card_eligibleSteps (n i : ℕ) :
    (eligibleSteps n i).card =
      ∑ j ∈ (Icc (i - 1) n).filter (fun j => j % 2 = (i - 1) % 2), n.choose j := by
  rw [card_eq_sum_card_fiberwise (f := card)
    (t := (Icc (i - 1) n).filter (fun j => j % 2 = (i - 1) % 2))]
  · refine sum_congr rfl fun j hj => ?_
    have hj' := mem_filter.mp hj
    have hlow := (mem_Icc.mp hj'.1).1
    have heq : (eligibleSteps n i).filter (fun s => s.card = j) =
        (univ : Finset (Fin n)).powersetCard j := by
      ext s
      simp only [eligibleSteps, mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and]
      constructor
      · exact And.right
      · intro hs
        exact ⟨⟨hs.symm ▸ hlow, hs.symm ▸ hj'.2⟩, hs⟩
    rw [heq, card_powersetCard, card_univ, Fintype.card_fin]
  · intro s hs
    obtain ⟨-, hle, hpar⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hle, by simpa using card_le_card (subset_univ s)⟩, hpar⟩

private theorem sum_choose_parity_tail (m k : ℕ) (hkm : k ≤ m) :
    ∑ j ∈ (Icc (k + 1) (m + 1)).filter (fun j => j % 2 = (k + 1) % 2), (m + 1).choose j =
      ∑ j ∈ Icc k m, m.choose j := by
  let P (j : ℕ) := j % 2 = (k + 1) % 2
  have hflip (j : ℕ) : P (j + 1) ↔ ¬ P j := by
    dsimp [P]
    omega
  have hpascal :
      ∑ j ∈ (Icc (k + 1) (m + 1)).filter P, (m + 1).choose j =
        ∑ j ∈ (Icc (k + 1) (m + 1)).filter P, (m.choose (j - 1) + m.choose j) := by
    refine sum_congr rfl fun j hj => ?_
    have hjpos : 0 < j := by have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
    simpa only [Nat.succ_sub_one] using Nat.choose_succ_succ m j
  have hshift :
      ∑ j ∈ (Icc (k + 1) (m + 1)).filter P, m.choose (j - 1) =
        ∑ j ∈ (Icc k m).filter (fun j => ¬ P j), m.choose j := by
    refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      have hjpos : j - 1 + 1 = j := by omega
      refine ⟨⟨by omega, by omega⟩, (hflip (j - 1)).1 ?_⟩
      simpa only [hjpos] using hj.2
    · intro j hj i hi heq
      simp only [mem_filter, mem_Icc] at hj hi
      omega
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj
      refine ⟨j + 1, ?_, by omega⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hflip _).2 hj.2⟩
  have hkeep :
      ∑ j ∈ (Icc (k + 1) (m + 1)).filter P, m.choose j =
        ∑ j ∈ (Icc k m).filter P, m.choose j := by
    rw [sum_filter, sum_filter]
    calc
      _ = ∑ j ∈ Icc k (m + 1), if P j then m.choose j else 0 := by
        apply sum_subset
        · intro j hj
          simp only [mem_Icc] at hj ⊢
          omega
        · intro j hj hj'
          simp only [mem_Icc] at hj hj'
          have heq : j = k := by omega
          subst j
          rw [ite_eq_right (show ¬ P k by dsimp [P]; omega)]
      _ = _ := by
        rw [sum_Icc_succ_top (Nat.le_trans hkm (Nat.le_succ m))]
        have hz : (if P (m + 1) then m.choose (m + 1) else 0) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
          split <;> rfl
        rw [hz, add_zero]
  change ∑ j ∈ (Icc (k + 1) (m + 1)).filter P, (m + 1).choose j = _
  rw [hpascal, sum_add_distrib, hshift, hkeep, sum_filter, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by
    dsimp only [P]
    by_cases hj : j % 2 = (k + 1) % 2 <;> simp [hj]

end smoothCapacityDist_eval_zero

open smoothCapacityDist_eval_zero in
/-- **Zero-capacity smooth words with a given last letter.** For $2 \le i \le n$, the number of
smooth words of length $n$ ending in $i$ with capacity $0$, that is, the value at $q = 0$ of their
capacity distribution $r(n, i; q)$, equals $\sum_{j=i-2}^{n-2} \binom{n-2}{j}$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 6 (`integers-2025-A5-thm-6`). -/
public theorem smoothCapacityDist_eval_zero (n i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) :
    (smoothCapacityDist n i).eval 0 = ∑ j ∈ Finset.Icc (i - 2) (n - 2), ((n - 2).choose j : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hpar := sum_choose_parity_tail m (i - 2) (by omega)
  rw [show i - 2 + 1 = i - 1 by omega] at hpar
  rw [smoothCapacityDist, capacityDist_eval_zero_eq_card,
    card_eq_card_eligibleSteps (m + 1) i (by omega), card_eligibleSteps, hpar, Nat.cast_sum,
    show m + 2 - 2 = m by omega]

end

namespace smoothWords_zero_capacity_count

private theorem sum_choose_Icc_zero (m : ℕ) :
    ∑ j ∈ Icc 0 m, (m.choose j : ℤ) = 2 ^ m := by
  have h : Icc 0 m = range (m + 1) := by
    ext j
    simp only [mem_Icc, mem_range]
    omega
  rw [h]
  exact_mod_cast Nat.sum_range_choose m

-- Appending a final one adds the preceding counts for last letters one and two.
private theorem eval_ending_one (m : ℕ) :
    (smoothCapacityDist (m + 2) 1).eval 0 = 2 ^ m := by
  induction m with
  | zero =>
    have h : ((smoothWords 1).filter fun w => w (Fin.last 0) = 2) = ∅ := by decide
    have hzero : smoothCapacityDist 1 2 = 0 := by
      rw [smoothCapacityDist_succ 0 2, h, capacityDist_eq_sum, sum_empty]
    rw [(smoothCapacityDist_boundary 2 (by omega)).2.2.2 (by omega),
      show (2 : ℕ) - 1 = 1 by decide, (smoothCapacityDist_boundary 1 le_rfl).1, hzero]
    simp
  | succ m ih =>
    rw [(smoothCapacityDist_boundary (m + 1 + 2) (by omega)).2.2.2 (by omega),
      show m + 1 + 2 - 1 = m + 2 by omega, Polynomial.eval_add, ih,
      smoothCapacityDist_eval_zero (m + 2) 2 le_rfl (by omega)]
    simp only [Nat.sub_self, Nat.add_sub_cancel, sum_choose_Icc_zero, pow_succ, mul_two]

private theorem eval_total_by_last (m : ℕ) :
    (capacityDist (smoothWords (m + 1))).eval 0 =
      ∑ i ∈ Icc 1 (m + 1), (smoothCapacityDist (m + 1) i).eval 0 := by
  rw [← Polynomial.eval_finsetSum]
  congr 1
  simp only [smoothCapacityDist_succ, capacityDist_eq_sum]
  exact (sum_fiberwise_of_maps_to
    (s := smoothWords (m + 1)) (t := Icc 1 (m + 1)) (g := fun w => w (Fin.last m))
    (fun w hw => (Fintype.mem_piFinset.mp (mem_filter.mp hw).1) (Fin.last m))
    (fun w => (Polynomial.X : ℤ[X]) ^ wordCapacity w)).symm

-- In the tails for last letters at least two, the j-th entry occurs for i = 2, ..., j + 2.
private theorem eval_total_add_two (m : ℕ) :
    (capacityDist (smoothWords (m + 2))).eval 0 =
      2 ^ m + ∑ j ∈ range (m + 1), ((j : ℤ) + 1) * (m.choose j : ℤ) := by
  have hs : Icc 1 (m + 2) = insert 1 (Icc 2 (m + 2)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [eval_total_by_last (m + 1), hs, sum_insert (by simp), eval_ending_one]
  congr 1
  calc
    _ = ∑ i ∈ Icc 2 (m + 2), ∑ j ∈ Icc (i - 2) m, (m.choose j : ℤ) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
      simpa only [Nat.add_sub_cancel] using smoothCapacityDist_eval_zero (m + 2) i hlo hhi
    _ = ∑ j ∈ range (m + 1), ∑ _i ∈ Icc 2 (j + 2), (m.choose j : ℤ) := by
      apply sum_comm'
      intro i j
      simp only [mem_Icc, mem_range]
      omega
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, Nat.card_Icc, show j + 2 + 1 - 2 = j + 1 by omega,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private theorem eval_total_add_three (m : ℕ) :
    (capacityDist (smoothWords (m + 3))).eval 0 = ((m : ℤ) + 5) * 2 ^ m := by
  have hweighted : ∑ j ∈ range (m + 2), (j : ℤ) * ((m + 1).choose j : ℤ) =
      ((m : ℤ) + 1) * 2 ^ m := by
    exact_mod_cast Nat.sum_range_mul_choose (m + 1)
  have hrow : ∑ j ∈ range (m + 2), ((m + 1).choose j : ℤ) = 2 ^ (m + 1) := by
    exact_mod_cast Nat.sum_range_choose (m + 1)
  rw [show m + 3 = m + 1 + 2 by omega, eval_total_add_two]
  simp only [add_mul, one_mul, sum_add_distrib, hweighted, hrow, pow_succ]
  ring

end smoothWords_zero_capacity_count

open smoothWords_zero_capacity_count in
/-- **Number of smooth words of capacity zero.** Let $r(n, i; q)$ be the capacity distribution of
the smooth words of length $n$ ending in $i$ and $r(n; q)$ that of all smooth words of length $n$,
so that $r(n, i; 0)$ and $r(n; 0)$ count the smooth words of capacity $0$. Then $r(1, 1; 0) = 1$
and $r(n, 1; 0) = 2^{n-2}$ for every $n \ge 2$; moreover $r(1; 0) = 1$, $r(2; 0) = 2$ and
$r(n; 0) = (n + 2) \cdot 2^{n-3}$ for every $n \ge 3$ (Mansour and Shattuck's Theorem 6, totals).

The paper states the formula for $r(n; 0)$ for $n \ge 2$; at $n = 2$ it reads $4 \cdot 2^{-1} = 2$,
so that case is stated separately.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 6 (`integers-2025-A5-thm-6`). -/
public theorem smoothWords_zero_capacity_count (n : ℕ) (hn : 2 ≤ n) :
    (smoothCapacityDist n 1).eval 0 = 2 ^ (n - 2) ∧ (smoothCapacityDist 1 1).eval 0 = 1 ∧
      (3 ≤ n → (capacityDist (smoothWords n)).eval 0 = (n + 2) * 2 ^ (n - 3)) ∧
        (capacityDist (smoothWords 2)).eval 0 = 2 ∧ (capacityDist (smoothWords 1)).eval 0 = 1 := by
  have hone := (smoothCapacityDist_boundary 1 le_rfl).1
  refine ⟨?_, by simp [hone], ?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simpa only [Nat.add_sub_cancel] using eval_ending_one m
  · intro hn'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, add_assoc,
      show (3 : ℤ) + 2 = 5 by decide] using eval_total_add_three m
  · norm_num [eval_total_add_two 0]
  · rw [eval_total_by_last 0]
    simp [hone]

end SmoothCapacity

end MetaMathlibExt
