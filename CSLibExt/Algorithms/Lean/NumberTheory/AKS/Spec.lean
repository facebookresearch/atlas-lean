/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The AKS primality test

The deterministic primality test of Agrawal, Kayal and Saxena as a Boolean function of `n`.
Write $L = \operatorname{size}(n)$ for the number of binary digits of $n$, so that
$2^{L-1} \le n < 2^L$ for $n \ge 1$. On input $n$ the test

1. rejects $n < 2$;
2. rejects $n$ if it is a perfect power $a^b$ with $b \ge 2$;
3. finds the least $r \ge 2$ such that $n^k \not\equiv 1 \pmod r$ for $1 \le k \le L^2$
   (`aksR`, searching at most up to $L^5 + 3$);
4. rejects $n$ if some $a$ with $2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$;
5. accepts $n$ if $n \le r$;
6. accepts $n$ exactly when $(X + a)^n \equiv X^n + a$ in $(\mathbb{Z}/n\mathbb{Z})[X]/(X^r - 1)$
   for every $a$ with $1 \le a \le \lfloor \sqrt{r L^2} \rfloor + 1$.

Using $L \ge \log_2 n$ in place of $\log_2 n$, and the least $r$ for which every power $n^k$ with
$k \le L^2$ avoids $1$ modulo $r$ (such an $r$ either shares a factor with $n$, which step 4
detects, or has $\operatorname{ord}_r(n) > L^2$), is the usual integer form of the test.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, the algorithm on p. 784.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

/-- **Perfect powers.** A natural number $n$ is a perfect power when $n = a^b$ for some natural
numbers $a$ and $b \ge 2$. -/
def IsPerfectPower (n : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ b ∧ a ^ b = n

/-- **AKS moduli.** A natural number $r$ is an AKS modulus for $n$ when $n^k \bmod r \ne 1$ for
every $k$ with $1 \le k \le L^2$, where $L = \operatorname{size}(n)$ is the number of binary
digits of $n$. -/
def IsGoodModulus (n r : ℕ) : Prop := ∀ k ∈ Finset.Icc 1 (Nat.size n ^ 2), n ^ k % r ≠ 1

instance (n r : ℕ) : Decidable (IsGoodModulus n r) := by
  unfold IsGoodModulus; infer_instance

/-- **Bounded search for an AKS modulus.** Starting from `r`, return the first AKS modulus for
`n` among `r, r + 1, …, r + fuel - 1`, or `r + fuel` if there is none. -/
def aksRAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if IsGoodModulus n r then r else aksRAux n fuel (r + 1)

/-- **The AKS modulus of `n`.** The least AKS modulus $r \ge 2$ for $n$ with $r \le L^5 + 3$,
where $L = \operatorname{size}(n)$ (or $L^5 + 4$ if there is none, which does not happen for
$n \ge 2$). -/
def aksR (n : ℕ) : ℕ := aksRAux n (Nat.size n ^ 5 + 2) 2

/-- **The AKS congruence bound.** The number of congruences the test checks:
$\lfloor \sqrt{r L^2} \rfloor + 1$, where $L = \operatorname{size}(n)$. The extra congruence
covers the case where one of the linear factors $X + a$ vanishes in the field of the proof. -/
def congBound (n r : ℕ) : ℕ := Nat.sqrt (r * Nat.size n ^ 2) + 1

/-- **The AKS congruence.** The congruence $(X + a)^n \equiv X^n + a$ modulo $X^r - 1$ in
$(\mathbb{Z}/n\mathbb{Z})[X]$, stated with remainders modulo the monic polynomial $X^r - 1$. -/
def CongHolds (n r a : ℕ) : Prop :=
  ((X + C (a : ZMod n)) ^ n) %ₘ (X ^ r - 1) = (X ^ n + C (a : ZMod n)) %ₘ (X ^ r - 1)

/-- **Small common factors.** Some $a$ with $2 \le a \le \min(r, n - 1)$ has $\gcd(a, n) > 1$. -/
def HasSmallFactor (n r : ℕ) : Prop := ∃ a ∈ Finset.Icc 2 (min r (n - 1)), 1 < Nat.gcd a n

open Classical in
/-- **The AKS test.** The Boolean outcome of the AKS primality test on $n$: true exactly when
$n \ge 2$, $n$ is not a perfect power, no $a$ with $2 \le a \le \min(r, n - 1)$ shares a factor
with $n$, and either $n \le r$ or every AKS congruence with $1 \le a \le$ `congBound n r` holds,
where $r$ = `aksR n`. -/
noncomputable def aksTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && !decide (IsPerfectPower n) && !decide (HasSmallFactor n (aksR n)) &&
    (decide (n ≤ aksR n) ||
      decide (∀ a ∈ Finset.Icc 1 (congBound n (aksR n)), CongHolds n (aksR n) a))

end Cslib.Algorithms.Lean.AKS
