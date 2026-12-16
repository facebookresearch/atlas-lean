/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CommaSequence

/-!
# Recovering the parent of a comma-child

`MetaMathlibExt.commaChild_parent_eq` recovers a parent from the digits of its child and
rules out a positive parent when the formula gives a negative integer.
-/

namespace MetaMathlibExt

/-- **Recovering the parent of a comma-child for any natural base parameter.**
For natural numbers $b$ and $m$, let $L_b(m)$ be the greatest exponent $e$ with $b^e \le m$
when $b \ge 2$ and $m > 0$, and zero otherwise. Define
$\ell_b(m) = \lfloor m / b^{L_b(m)} \rfloor$. This is the leading base-$b$ digit when
$b \ge 2$ and $m > 0$; for $b = 0$ or $b = 1$ it is just $m$.

Given a positive integer $k$ and a natural number $y < b$, put
$m = k + b(k \bmod b) + y$. The digit $y$ is a candidate for $k$ exactly when $m > 0$
and $\ell_b(m) = y$. A positive integer $k$ is a parent of a natural number $n$ if
some such candidate gives $n = m$. In particular, $b = 0$ allows no digit, and at $b = 1$
the only possible digit is $0$ and gives $m = k$, so it is not a candidate for positive $k$.
Remainders are natural-number remainders, with $a \bmod 0 = a$.

Set $f = \ell_b(n)$, $x = \max(n-f, 0) \bmod b$, and $R = n - xb - f$, where the maximum
expresses truncated natural subtraction but the two subtractions defining $R$ are in
$\mathbb{Z}$. Every positive parent $k$ of $n$ satisfies $k = R$ as an integer. If $R < 0$,
then $n$ has no positive parent.

Source: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and
David W. Wilson, *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci
Quarterly 62 (2024), no. 3, Lemma 5.3 (p. 222, equation (5.9)) treats $b \ge 2$.
The extension to arbitrary natural $b$ is derived here. -/
public theorem commaChild_parent_eq_any_base (b n : ℕ) :
    (∀ k : ℕ, 0 < k → (∃ y : Fin b, IsCommaCandidate b k y ∧ n = k + b * (k % b) + y.val) →
      (k : ℤ) = n - ((n - commaMsd b n) % b : ℕ) * b - commaMsd b n) ∧
    ((n : ℤ) - ((n - commaMsd b n) % b : ℕ) * b - commaMsd b n < 0 →
      ¬ ∃ k : ℕ, 0 < k ∧ ∃ y : Fin b, IsCommaCandidate b k y ∧ n = k + b * (k % b) + y.val) := by
  refine (and_iff_left_of_imp ?_).2 ?_
  · rintro recover hneg ⟨k, hk, y, hy, hn⟩
    rw [← recover k hk ⟨y, hy, hn⟩] at hneg
    omega
  · rintro k _ ⟨y, hy, rfl⟩
    rw [hy.2, Nat.add_sub_cancel, Nat.add_mul_mod_self_left]
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_comm (b : ℤ)]
    omega

-- Keep the source hypothesis and its original name for named-argument callers.
set_option linter.unusedVariables false in
/-- **Recovering the parent of a comma-child.** Fix a base $b \ge 2$ and a natural number $n$.
Call $n$ a comma-child of $k$ if $n = k + b\,(k \bmod b) + y$ for some comma candidate digit $y$
of $k$ in base $b$. Let $f$ be the most significant base-$b$ digit of $n$ and let
$x = (n - f) \bmod b$. If $n$ is a comma-child of a positive integer $k$, then
$k = n - x b - f$; and if the integer $n - x b - f$ is negative, then $n$ is not a comma-child
of any positive integer. The base bound is kept to match the source; the proof uses the
arbitrary-base companion `commaChild_parent_eq_any_base`.

Source: Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and
David W. Wilson, *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci
Quarterly 62 (2024), no. 3, Lemma 5.3 (`fq-2024-sloane05302024-lem-5.3`). -/
@[nolint unusedArguments] -- `hb` keeps the cited statement and the named-argument API.
public theorem commaChild_parent_eq (b n : ℕ) (hb : 2 ≤ b) :
    (∀ k : ℕ, 0 < k → (∃ y : Fin b, IsCommaCandidate b k y ∧ n = k + b * (k % b) + y.val) →
      (k : ℤ) = n - ((n - commaMsd b n) % b : ℕ) * b - commaMsd b n) ∧
    ((n : ℤ) - ((n - commaMsd b n) % b : ℕ) * b - commaMsd b n < 0 →
      ¬ ∃ k : ℕ, 0 < k ∧ ∃ y : Fin b, IsCommaCandidate b k y ∧ n = k + b * (k % b) + y.val) :=
  commaChild_parent_eq_any_base b n

end MetaMathlibExt
