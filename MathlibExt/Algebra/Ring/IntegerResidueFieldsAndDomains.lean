/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Int.Basic

/-!
# Prime moduli characterize integer residue fields and domains

For a positive integer `n`, the quotient ring `ℤ ⧸ (n)` is a field exactly when `(n)` is maximal,
and an integral domain exactly when `(n)` is prime. In the principal ideal domain `ℤ`, the nonzero
prime ideal `(n)` is maximal, and `(n)` is prime exactly when `n` is a prime number.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2
(2008), Examples 7.11 and 7.19.
-/

namespace MetaMathlibExt

/-- For `n ≠ 0`, the ideal `(n)` of `ℤ` is prime exactly when `n` is a prime number. -/
private theorem span_natCast_isPrime_iff {n : ℕ} (hn : n ≠ 0) :
    (Ideal.span {(n : ℤ)}).IsPrime ↔ n.Prime := by
  rw [Ideal.span_singleton_prime (by exact_mod_cast hn), Nat.prime_iff_prime_int]

@[expose] public section

/-- **Prime moduli characterize integer residue fields and domains.** For each positive integer
$n$, the quotient ring $\mathbb Z/n\mathbb Z$ is a field precisely when $n$ is prime. For $n > 1$,
the condition that $\mathbb Z/n\mathbb Z$ is an integral domain is likewise equivalent to primality
of $n$.

Here $\mathbb Z/n\mathbb Z$ is the quotient ring `ℤ ⧸ Ideal.span {(n : ℤ)}`.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2
(2008), <https://shoup.net/ntb/ntb-v2.pdf>, §7.1.1, Example 7.11, p. 170, and §7.1.2,
Example 7.19, p. 171. -/
public theorem isField_quotient_iff_prime_and_isDomain_quotient_iff_prime :
    (∀ n : ℕ, 0 < n → (IsField (ℤ ⧸ Ideal.span {(n : ℤ)}) ↔ n.Prime)) ∧
      ∀ n : ℕ, 1 < n → (IsDomain (ℤ ⧸ Ideal.span {(n : ℤ)}) ↔ n.Prime) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient, ← span_natCast_isPrime_iff hn.ne']
    refine ⟨fun h => h.isPrime, fun h => ?_⟩
    have hne : Ideal.span {(n : ℤ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hn.ne'
    exact IsPrime.to_maximal_ideal hne
  · rw [Ideal.Quotient.isDomain_iff_prime, span_natCast_isPrime_iff (by omega)]

end

end MetaMathlibExt
