/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Primitive roots and quadratic nonresidues at safe primes

Euler's criterion excludes squares from the generators at an odd prime. When the group order
is twice a prime, the other possible obstruction to generation is a square equal to one.

## References

* W. Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, Theorem 2.5.8,
  pp. 42–43 and Proposition 4.2.1, pp. 73–74, <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Primitive roots are quadratic nonresidues.** A nonzero residue of order $p-1$ modulo an
odd prime $p$ is not a square.

Source: W. Stein, *Elementary Number Theory*, Proposition 4.2.1, pp. 73–74,
<https://wstein.org/ent/ent.pdf>; derived here by applying Euler's criterion to a generator. -/
public theorem not_isSquare_of_primitive_order {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {x : ZMod p} (hx : x ≠ 0) (hg : orderOf x = p - 1) : ¬ IsSquare x := by
  intro hs
  have hd := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p hx).mp hs)
  rw [hg] at hd
  have := Nat.le_of_dvd (by omega : 0 < p / 2) hd; omega

/-- **Generators at a safe prime.** If $p=2q+1$ with $p,q$ prime and $q$ odd, a nonzero
residue modulo $p$ has order $p-1$ exactly when it is neither a square nor minus one.

Source: W. Stein, *Elementary Number Theory*, Theorem 2.5.8, pp. 42–43 and Proposition 4.2.1,
pp. 73–74, <https://wstein.org/ent/ent.pdf>; this safe-prime characterization is derived here by checking the two prime divisors of the group order in Euler's criterion. -/
public theorem primitive_order_safe_prime_iff {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hq2 : 2 < q) (hp : p = 2 * q + 1) {x : ZMod p} (hx : x ≠ 0) :
    orderOf x = p - 1 ↔ ¬ IsSquare x ∧ x ≠ -1 := by
  have hcard : p - 1 = 2 * q := by omega
  constructor
  · intro h
    refine ⟨not_isSquare_of_primitive_order (by omega) hx h, ?_⟩
    intro he
    have hh : x^2 = 1 := by rw [he, neg_one_sq]
    have hd := orderOf_dvd_of_pow_eq_one hh
    rw [h] at hd; have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  · rintro ⟨hs, hn⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (ZMod.pow_card_sub_one_eq_one hx)
    intro l hl hd
    rw [hcard] at hd ⊢
    rcases hl.dvd_mul.mp hd with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
      subst l; rw [Nat.mul_div_cancel_left _ (by decide)]
      intro H; apply hs; apply (ZMod.euler_criterion p hx).mpr
      rwa [show p / 2 = q by omega]
    · have he := (Nat.prime_dvd_prime_iff_eq hl hq).mp h
      subst l; rw [Nat.mul_div_cancel _ hq.pos]
      intro H; rcases sq_eq_one_iff.mp H with hh | hh
      · exact hs (hh ▸ IsSquare.one)
      · exact hn hh

end MathlibExt.NumberTheory
