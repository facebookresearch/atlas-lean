/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.BigOperators

/-!
# Chinese remaindering for polynomial congruence fibers

## References

* K. Conrad, *The Chinese remainder theorem*, §4, Theorem 4.13.
-/

namespace Polynomial

/-- **Multiplicativity of polynomial congruence counts.** For $f\in\mathbb Z[X]$, an integer
$a$, and coprime moduli $m,n$, the number of solutions of $f(x)=a$ modulo $mn$ is
the product of the corresponding counts modulo $m$ and $n$. At modulus zero the statement
uses $\mathbb Z$ and `Nat.card` (zero for an infinite fiber).

Source: K. Conrad,
[*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf),
§4, Theorem 4.13, p. 8, states the prime-power count for roots modulo a positive integer.
The two-modulus formula for the fiber at $a$, including modulus zero, is proved here. -/
public theorem card_congruence_fiber_mul (f : ℤ[X]) (a : ℤ) {m n : ℕ} (h : m.Coprime n) :
    Nat.card {x : ZMod (m*n) // f.aeval x = a} =
      Nat.card {x : ZMod m // f.aeval x = a} * Nat.card {x : ZMod n // f.aeval x = a} := by
  let e := (ZMod.chineseRemainder h).toIntAlgEquiv
  rw [← Nat.card_prod]
  apply Nat.card_congr
  let P (d : ℕ) (x : ZMod d) := f.aeval x = (a : ZMod d)
  refine (e.toEquiv.subtypeEquiv (q := fun y => P m y.1 ∧ P n y.2) ?_).trans
    (Equiv.subtypeProdEquivProd (p := P m) (q := P n))
  intro x
  change f.aeval x = a ↔ f.aeval (e x).1 = a ∧ f.aeval (e x).2 = a
  rw [← e.injective.eq_iff, ← aeval_algHom_apply, aeval_prod_apply, map_intCast, Prod.ext_iff]
  rfl

/-- **Prime-power product for polynomial congruences.** Let $f\in\mathbb Z[X]$, $a\in\mathbb Z$,
and let $m$ be a positive integer. For each prime divisor $p$ of $m$, let $q_p$ be the largest
power of $p$ dividing $m$. The number of classes $x$ modulo $m$ satisfying $f(x)\equiv a\pmod m$
is the product, over those primes, of the corresponding counts modulo $q_p$. For $m=1$ the empty
product is one, the number of solution classes modulo one.

Source: K. Conrad,
[*The Chinese remainder theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf),
§4, Theorem 4.13, p. 8, applied to $f-a$. The source does not single out $m=1$. -/
public theorem card_congruence_fiber_prime_powers (f : ℤ[X]) (a : ℤ) {m : ℕ} (hm : m ≠ 0) :
    Nat.card {x : ZMod m // f.aeval x = a} =
      ∏ p : m.primeFactors, Nat.card {x : ZMod (p ^ m.factorization p) // f.aeval x = a} := by
  let e := (ZMod.equivPi m hm).toIntAlgEquiv
  rw [← Nat.card_pi]
  apply Nat.card_congr
  refine (e.toEquiv.subtypeEquiv (q := fun y => ∀ p : m.primeFactors,
    f.aeval (y p) = (a : ZMod (p ^ m.factorization p))) ?_).trans
    (Equiv.subtypePiEquivPi (p := fun p : m.primeFactors => fun x : ZMod (p ^ m.factorization p) =>
      f.aeval x = (a : ZMod (p ^ m.factorization p))))
  intro x
  change f.aeval x = a ↔ ∀ p, f.aeval (e x p) = a
  rw [← e.injective.eq_iff, ← aeval_algHom_apply, aeval_pi_apply, map_intCast, funext_iff]
  rfl

end Polynomial
