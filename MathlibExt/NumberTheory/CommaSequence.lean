/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Fin.Basic

namespace MetaMathlibExt

@[expose] public section

/-- **Most significant digit.** For natural numbers $b$ and $m$, let $k$ be the base-$b$
logarithm of $m$ rounded down, that is, the largest $k$ with $b^k \le m$ when $b \ge 2$ and
$m \ge 1$, and $k = 0$ otherwise. The most significant digit of $m$ in base $b$ is
$\lfloor m / b^k \rfloor$. When $b \ge 2$ and $m \ge 1$ this is the leading digit of the
base-$b$ expansion of $m$.

Source: source lines 183-193, concept `jis_term_0c062437479f9d4e43de4e3f`. -/
public def commaMsd (b m : Nat) : Nat :=
  m / b ^ Nat.log b m

/-- **Comma candidate digits.** Let $b$ and $n$ be natural numbers and let $y$ be a digit with
$0 \le y < b$. Put $m = n + b\,(n \bmod b) + y$, where $n \bmod b$ is the remainder of $n$ on
division by $b$. Then $y$ is a comma candidate for $n$ in base $b$ if $m > 0$ and the most
significant base-$b$ digit of $m$ equals $y$.

For such a candidate $y$ in base $b \ge 2$, the difference $m - n = b\,(n \bmod b) + y$ is
written with the base-$b$ digits $n \bmod b$ and $y$: the last digit of $n$ followed by the
leading digit of $m$.

Source: source lines 183-193, concept `jis_term_0c062437479f9d4e43de4e3f`. -/
public def IsCommaCandidate (b n : Nat) (y : Fin b) : Prop :=
  let m := n + b * (n % b) + y.val
  0 < m ∧ commaMsd b m = y.val

/-- **Comma successor.** Let $b$, $n$ and $m$ be natural numbers. Then $m$ is the comma successor
of $n$ in base $b$ if there is a comma candidate digit $y < b$ for $n$ in base $b$ such that
$m = n + b\,(n \bmod b) + y$ and no digit $y' < y$ is a comma candidate for $n$ in base $b$.

Taking the least candidate $y$ makes $m$ the smallest possible next term.

Source: source lines 183-193, concept `jis_term_0c062437479f9d4e43de4e3f`. -/
public def IsCommaSucc (b n m : Nat) : Prop :=
  ∃ y : Fin b, IsCommaCandidate b n y ∧ m = n + b * (n % b) + y.val ∧
    ∀ y' : Fin b, y'.val < y.val → ¬ IsCommaCandidate b n y'

/-- **Comma-terminal numbers.** Let $b$ and $n$ be natural numbers. Then $n$ is comma-terminal in
base $b$ if no digit $y$ with $0 \le y < b$ is a comma candidate for $n$ in base $b$, so $n$ has
no comma successor in base $b$.

Source: source lines 183-193, concept `jis_term_0c062437479f9d4e43de4e3f`. -/
public def IsCommaTerminal (b n : Nat) : Prop :=
  ∀ y : Fin b, ¬ IsCommaCandidate b n y

/-- **Infinite comma sequences.** Let $b$ and $v$ be natural numbers and let
$a : \mathbb{N} \to \mathbb{N}$ be a sequence. Then $a$ is an infinite comma sequence in base $b$
starting at $v$ if $b \ge 2$, $v > 0$, $a_1 = v$, and for every $n \ge 1$ the term $a_{n+1}$ is
the comma successor of $a_n$ in base $b$.

Indexing starts at $1$; the value $a_0$ is unconstrained.

Source: source lines 183-193, concept `jis_term_0c062437479f9d4e43de4e3f`. -/
public def IsInfiniteCommaSeq (b v : Nat) (a : Nat → Nat) : Prop :=
  2 ≤ b ∧ 0 < v ∧ a 1 = v ∧ ∀ n, 1 ≤ n → IsCommaSucc b (a n) (a (n + 1))

/-- **Terminating comma sequences.** Let $b$ and $v$ be natural numbers. The comma sequence in
base $b$ starting at $v$ terminates if $b \ge 2$, $v > 0$, and there is no infinite comma
sequence in base $b$ starting at $v$.

Source: source lines 183-193, concept `jis_term_0c062437479f9d4e43de4e3f`. -/
public def IsCommaTerminating (b v : Nat) : Prop :=
  2 ≤ b ∧ 0 < v ∧ ¬ ∃ a : Nat → Nat, IsInfiniteCommaSeq b v a

/-- **Leading digit from power and digit bounds.** If `b ^ k ≤ n < b ^ (k + 1)` and
`d * b ^ k ≤ n < (d + 1) * b ^ k`, then `d` is the leading digit of `n` in base `b`. -/
public theorem comma_msd_eq_of_pow_bounds {b n k d : ℕ} (hlo : b ^ k ≤ n)
    (hhi : n < b ^ (k + 1)) (hdlo : d * b ^ k ≤ n) (hdhi : n < (d + 1) * b ^ k) :
    commaMsd b n = d := by
  rw [commaMsd, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
  exact Nat.div_eq_of_lt_le hdlo hdhi

/-- **Recognizing candidates from a positive starting value.** When `0 < n`, a digit `y` is a
candidate exactly when it is the leading digit after adding `b * (n % b) + y` to `n`. -/
public theorem is_comma_candidate_iff_of_pos {b n : ℕ} {y : Fin b} (hn : 0 < n) :
    IsCommaCandidate b n y ↔ commaMsd b (n + b * (n % b) + y.val) = y.val := by
  change (0 < n + b * (n % b) + y.val ∧ _) ↔ _
  exact and_iff_right (by omega)

/-- **The least candidate gives the comma successor.** The successor is obtained by adding
`b * (n % b) + y` for the least element `y` of the set of candidate digits. -/
public theorem is_comma_succ_iff_isLeast {b n m : ℕ} :
    IsCommaSucc b n m ↔ ∃ y : Fin b, IsLeast {z | IsCommaCandidate b n z} y ∧
      m = n + b * (n % b) + y.val := by
  constructor
  · rintro ⟨y, hy, hm, hmin⟩
    exact ⟨y, ⟨hy, fun z hz => le_of_not_gt fun hlt => hmin z hlt hz⟩, hm⟩
  · rintro ⟨y, ⟨hy, hmin⟩, hm⟩
    exact ⟨y, hy, hm, fun z hlt hz => (hmin hz).not_gt hlt⟩

private theorem comma_msd_two_of_pos {n : ℕ} (hn : 0 < n) : commaMsd 2 n = 1 := by
  have hlo := Nat.pow_log_le_self 2 hn.ne'
  have hhi := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  exact comma_msd_eq_of_pow_bounds hlo hhi (by simpa only [Nat.one_mul] using hlo)
    (by simpa only [Nat.pow_succ'] using hhi)

/-- **The binary comma successor.** In base two the candidate digit is always `1`, so `m` is the
comma successor of `n` exactly when `m = n + 2 * (n % 2) + 1`. -/
public theorem is_comma_succ_two_iff {n m : ℕ} :
    IsCommaSucc 2 n m ↔ m = n + 2 * (n % 2) + 1 := by
  let y : Fin 2 := 1
  have hc : IsCommaCandidate 2 n y := ⟨by change 0 < n + 2 * (n % 2) + 1; omega,
    comma_msd_two_of_pos (by change 0 < n + 2 * (n % 2) + 1; omega)⟩
  have isLeast : IsLeast {z | IsCommaCandidate 2 n z} y := by
    refine ⟨hc, ?_⟩
    intro z hz
    change IsCommaCandidate 2 n z at hz
    have hzval := hz.2
    rw [comma_msd_two_of_pos hz.1] at hzval
    change 1 ≤ z.val
    omega
  rw [is_comma_succ_iff_isLeast]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hz.unique isLeast]
    rfl
  · exact fun h => ⟨y, isLeast, h⟩

/-- **A successor rules out terminality.** A comma successor supplies a candidate digit,
which a terminal value does not have. -/
public theorem IsCommaSucc.not_terminal {b n m : ℕ} (h : IsCommaSucc b n m) :
    ¬ IsCommaTerminal b n := by
  obtain ⟨y, hy, -⟩ := is_comma_succ_iff_isLeast.mp h
  exact fun hterm => hterm y hy.1

end

end MetaMathlibExt
