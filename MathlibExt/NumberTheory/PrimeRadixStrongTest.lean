/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The prime-radix strong probable-prime test

## References

* J. M. Grau and A. M. Oller-Marcén, *A primality test for $Kp^n+1$ numbers*, Theorem 8.
-/

namespace Nat
open Polynomial

private theorem tower {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] (x : F) (e : ℕ)
    (h : x ^ (p ^ e) = 1) : x = 1 ∨ ∃ j < e, (cyclotomic p F).eval (x ^ (p ^ j)) = 0 := by
  induction e with
  | zero => exact Or.inl (by simpa using h)
  | succ e ih =>
    by_cases h₀ : x ^ (p ^ e) = 1
    · rcases ih h₀ with h | ⟨j, hj, hy⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, hy⟩
    · refine Or.inr ⟨e, Nat.lt_succ_self e, ?_⟩
      have he := congrArg (Polynomial.eval (x ^ (p ^ e))) (cyclotomic_prime_mul_X_sub_one F p)
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow] at he
      have htop : (x ^ (p ^ e)) ^ p = 1 := by simpa only [← pow_mul, _root_.pow_succ] using h
      rw [htop, sub_self] at he
      exact (_root_.mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h₀)

/-- **Prime-radix strong probable-prime test.** If $N=Kp^e+1$ and both $p$ and $N$ are prime,
then for each nonzero residue $a$ modulo $N$ either $a^K=1$, or some $0\le j<e$ satisfies
$\Phi_p(a^{Kp^j})=0$ modulo $N$. In particular a prime cannot fail this test.

Source: J. M. Grau and A. M. Oller-Marcén, [*A primality test for $Kp^n+1$ numbers*](https://arxiv.org/pdf/1011.4836v3), §3, Theorem 8, p. 4.
The source assumes $K$ even and $\gcd(K,p)=1$, and the version without these is derived here. -/
public theorem prime_radix_strong_test {N K p e : ℕ} (hN : N.Prime) (hp : p.Prime)
    (hn : N = K * p ^ e + 1) {a : ZMod N} (ha : a ≠ 0) :
    a ^ K = 1 ∨ ∃ j < e, (cyclotomic p (ZMod N)).eval (a ^ (K * p ^ j)) = 0 := by
  have : Fact N.Prime := ⟨hN⟩
  have : Fact p.Prime := ⟨hp⟩
  have h : (a ^ K) ^ (p ^ e) = 1 := by
    rw [← pow_mul, ← show N - 1 = K * p ^ e by omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  simpa only [pow_mul] using tower (p := p) (a ^ K) e h

end Nat
