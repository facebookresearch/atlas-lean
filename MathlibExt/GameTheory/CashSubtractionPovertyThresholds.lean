/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# NIM with Cash when at least one player is poor

Cash is public and belongs to the individual players. It is paid out, not transferred to the
opponent. A block of cash means the price of one smallest legal removal.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CashSubtraction

/-- **Cash subtraction rules.**
A ruleset is a nonempty finite set of positive integers. Its elements are the permitted
removal sizes, measured in stones, and each stone costs the active player one dollar.

Source: William Gasarch, John Purtilo and Douglas Ulrich,
[*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1), 12 November 2015, Definition 1.6. -/
structure Rules where
  sizes : Finset ℕ
  nonempty : sizes.Nonempty
  positive : ∀ a ∈ sizes, 0 < a

namespace Rules

/-- **Price of a minimum move.**
For a nonempty finite set of permitted positive integer removals, $m$ is its smallest
member: removing $m$ stones costs $m$ dollars of the active player's cash.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, Definition 1.6. -/
def m (R : Rules) : ℕ := R.sizes.min' R.nonempty

private theorem min_mem (R : Rules) : R.m ∈ R.sizes := R.sizes.min'_mem _
private theorem min_pos (R : Rules) : 0 < R.m := R.positive _ R.min_mem
private theorem min_le (R : Rules) {a} (ha : a ∈ R.sizes) : R.m ≤ a := R.sizes.min'_le a ha

/-- **Winning by legal, paid removals.**
For a nonempty finite set of positive integer removal sizes, let $n,d,e$ be nonnegative
integers: the heap size, active player's cash and opponent's cash. A winning move chooses an
allowed $a\le n$ with $a\le d$, leaving the opponent to move from $(n-a,e,d-a)$. Both
differences are natural subtraction, $\max(n-a,0)$ and $\max(d-a,0)$. A player who cannot
remove and pay loses, even if stones remain.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, Definition 1.6 and Notation 1.7. -/
def Wins (R : Rules) (n d e : ℕ) : Prop :=
  ∃ a : {a // a ∈ R.sizes}, ∃ _ : a.val ≤ n, a.val ≤ d ∧ ¬ R.Wins (n - a.val) e (d - a.val)
termination_by n
decreasing_by
  have hp := R.positive _ a.property
  exact Nat.sub_lt (lt_of_lt_of_le hp ‹a.val ≤ n›) hp

/-- **A winning option in NIM with Cash.**
For nonnegative integer heap size $n$ and public balances $d,e$, with $d$ belonging to the
player on turn, a win requires and is guaranteed by an affordable removal from the nonempty
finite set of positive allowed sizes that leaves the next player losing. The residuals are
$\max(n-a,0)$ stones and $\max(d-a,0)$ dollars for the player who just paid $a$.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, Definition 1.6 and §3, normal-play move criterion. -/
theorem wins_iff (R : Rules) (n d e : ℕ) : R.Wins n d e ↔
    ∃ a ∈ R.sizes, a ≤ n ∧ a ≤ d ∧ ¬ R.Wins (n - a) e (d - a) := by
  rw [Wins]; exact ⟨fun ⟨a, hn, hd, h⟩ => ⟨_, a.property, hn, hd, h⟩,
    fun ⟨a, ha, hn, hd, h⟩ => ⟨⟨a, ha⟩, hn, hd, h⟩⟩

end Rules

/-- **Poverty cutoff for the player on turn.**
For nonnegative integer heap size $n$ and positive minimum move $m$, write $n=2mq+i$ with
$0\le i<2m$. The first player is poor when their nonnegative integer balance is strictly
below $mq+\min(i+1,m)$.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, Definition 3.1, first cutoff. -/
def first (m n : ℕ) := n / (2 * m) * m + min (n % (2 * m) + 1) m

/-- **Poverty cutoff for the waiting player.**
For nonnegative integer heap size $n$ and positive minimum move $m$, write $n=2mq+i$ with
$0\le i<2m$. The second player is poor when their nonnegative integer balance is strictly
below $mq+\max(i+1-m,0)$, using truncated natural subtraction in the last summand.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, Definition 3.1, second cutoff. -/
def second (m n : ℕ) := n / (2 * m) * m + (n % (2 * m) + 1 - m)

private lemma blocks {m : ℕ} (hm : 0 < m) (q i : ℕ) (hi : i < 2 * m) :
    first m (2 * m * q + i) = q * m + min (i + 1) m ∧
    second m (2 * m * q + i) = q * m + (i + 1 - m) := by
  simp [first, second, Nat.mul_add_div (show 0 < 2 * m by omega), Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi]

private lemma decomp {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ q i, n = 2 * m * q + i ∧ i < 2 * m :=
  ⟨_, _, (Nat.div_add_mod n (2 * m)).symm, Nat.mod_lt _ (by omega)⟩

private lemma shifts {m : ℕ} (hm : 0 < m) (n : ℕ) :
    second m (n + m) = first m n ∧ first m (n + m) = second m n + m := by
  obtain ⟨q, i, rfl, hi⟩ := decomp hm n
  obtain ⟨hf, hs⟩ := blocks hm q i hi
  rw [hf, hs]
  by_cases h : i < m
  · rw [Nat.add_assoc]
    obtain ⟨hf', hs'⟩ := blocks hm q (i + m) (by omega)
    rw [hf', hs']; omega
  · have he : 2 * m * q + i + m = 2 * m * (q + 1) + (i - m) := by rw [Nat.mul_succ]; omega
    rw [he]
    obtain ⟨hf', hs'⟩ := blocks hm (q + 1) (i - m) (by omega)
    rw [hf', hs', Nat.succ_mul]; omega

private lemma first_succ {m : ℕ} (hm : 0 < m) (n : ℕ) : first m (n + 1) ≤ first m n + 1 := by
  obtain ⟨q, i, rfl, hi⟩ := decomp hm n
  rw [(blocks hm q i hi).1]
  by_cases h : i + 1 < 2 * m
  · rw [Nat.add_assoc, (blocks hm q (i + 1) h).1]; omega
  · have he : 2 * m * q + i + 1 = 2 * m * (q + 1) + 0 := by rw [Nat.mul_succ]; omega
    rw [he, (blocks hm (q + 1) 0 (by omega)).1, Nat.succ_mul]; omega

private lemma first_add {m : ℕ} (hm : 0 < m) (n k : ℕ) : first m (n + k) ≤ first m n + k := by
  induction k with
  | zero => simp
  | succ k ih => exact le_trans (first_succ hm (n + k)) (by omega)

private lemma after_payment {m n d a : ℕ} (hm : 0 < m) (hma : m ≤ a) (hn : a ≤ n)
    (hd : a ≤ d) (hpoor : d < first m n) : d - a < second m (n - a) := by
  have h := first_add hm ((n - a) + m) (a - m)
  rw [show n - a + m + (a - m) = n by omega, (shifts hm (n - a)).2] at h
  omega

private lemma separation {m : ℕ} (hm : 0 < m) (n d e : ℕ) :
    (first m n ≤ d → e < second m n → e / m < d / m) ∧
    (d < first m n → second m n ≤ e → d / m ≤ e / m) := by
  obtain ⟨q, i, rfl, hi⟩ := decomp hm n
  obtain ⟨hf, hs⟩ := blocks hm q i hi; rw [hf, hs]
  have divle {x : ℕ} (h : x < (q + 1) * m) : x / m ≤ q :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr h)
  constructor
  · intro hd he
    by_cases h : i < m
    · have hq : e / m < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      exact hq.trans_le ((Nat.le_div_iff_mul_le hm).mpr (by omega))
    · have hd' : q + 1 ≤ d / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.succ_mul]; omega)
      have he' := divle (x := e) (by rw [Nat.succ_mul]; omega)
      omega
  · intro hd he
    exact (divle (by rw [Nat.succ_mul]; omega)).trans ((Nat.le_div_iff_mul_le hm).mpr (by omega))

namespace Rules

/-- **Cash-block comparisons decide the poor player's game.**
Fix a finite nonempty set of positive integer removals with minimum $m$, a nonnegative heap
size $n$, and public nonnegative integer balances $d$ (player on turn) and $e$ (opponent).
A move costs one dollar per stone, charged to the mover. Write $n=2mq+i$, $0\le i<2m$.
If $e<mq+\max(i+1-m,0)$ and $\lfloor d/m\rfloor>\lfloor e/m\rfloor$, the mover can win.
If $d<mq+\min(i+1,m)$ and $\lfloor d/m\rfloor\le\lfloor e/m\rfloor$, the mover loses.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, §3, Theorem 3.5, both parts. -/
theorem wins_of_poverty_comparisons (R : Rules) (n d e : ℕ) :
    (e < second R.m n → e / R.m < d / R.m → R.Wins n d e) ∧
    (d < first R.m n → d / R.m ≤ e / R.m → ¬ R.Wins n d e) := by
  induction n using Nat.strong_induction_on generalizing d e with
  | ind n ih =>
    have hm := R.min_pos
    constructor
    · intro hp hq
      have hn : R.m ≤ n := by
        by_contra! h
        have ht := (blocks hm 0 n (by omega)).2
        simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at ht
        omega
      have hd : R.m ≤ d := by
        by_contra! h; rw [Nat.div_eq_of_lt h] at hq; exact Nat.not_lt_zero _ hq
      have he := (shifts hm (n - R.m)).1
      rw [Nat.sub_add_cancel hn] at he
      apply (R.wins_iff ..).mpr
      refine ⟨R.m, R.min_mem, hn, hd, (ih (n - R.m) (by omega) e (d - R.m)).2 (by omega) ?_⟩
      have hh := Nat.div_eq_sub_div hm hd
      omega
    · intro hp hq hwin
      obtain ⟨a, ha, hn, hd, hlose⟩ := (R.wins_iff ..).mp hwin
      have hma := R.min_le ha
      apply hlose ((ih (n - a) (by omega) e (d - a)).1 (after_payment hm hma hn hd hp) ?_)
      have hh := Nat.div_eq_sub_div hm (hma.trans hd)
      have hh' := Nat.div_le_div_right (c := R.m) (show d - a ≤ d - R.m by omega)
      omega

/-- **Winner classification when either balance is poor.**
For a nonempty finite set of positive integer removals with minimum $m$, take nonnegative
integer heap size $n$ and public integer balances $d,e\ge0$, with $d$ the mover's. Removing
$a$ stones costs the mover $a$ dollars; inability to move loses. Write $n=2mq+i$, $0\le i<2m$.
Poverty means a balance strictly below its own cutoff: $mq+\min(i+1,m)$ for the mover and
$mq+\max(i+1-m,0)$ for the opponent. If exactly one player is poor, that player loses. When
both are poor, the mover wins precisely when their cash buys more minimum moves than the
opponent's cash does. No case with two nonpoor balances is classified here.

Source: Gasarch, Purtilo and Ulrich, [*NIM with Cash*](https://arxiv.org/pdf/1511.04035v1),
12 November 2015, §3, Theorem 3.7, all three cases. -/
theorem poverty_classification (R : Rules) (n d e : ℕ) :
    (first R.m n ≤ d → e < second R.m n → R.Wins n d e) ∧
    (d < first R.m n → second R.m n ≤ e → ¬ R.Wins n d e) ∧
    (d < first R.m n → e < second R.m n → (R.Wins n d e ↔ e / R.m < d / R.m)) := by
  obtain ⟨win, lose⟩ := R.wins_of_poverty_comparisons n d e
  obtain ⟨gt, le⟩ := separation R.min_pos n d e
  exact ⟨fun hd he => win he (gt hd he), fun hd he => lose hd (le hd he),
    fun hd he => ⟨fun hw => lt_of_not_ge (fun h => lose hd h hw), win he⟩⟩

end Rules

end MathlibExt.GameTheory.CashSubtraction
