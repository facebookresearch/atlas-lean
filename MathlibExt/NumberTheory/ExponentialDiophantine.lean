/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The exponential Diophantine equation `19^x + 151^y = z^2`

Corollary 1 of Shalini Choudhury and Naba Kanta Sarma,
"On the Diophantine Equations `(p+a)^x + p^y = z^2` and
`(p+a)^x - p^y = z^2` where `p` and `p+a` Are Odd
Primes", *INTEGERS* 26 (2026), Article A87
(<https://math.colgate.edu/~integers/vol26.html>).

The left side is always `2` modulo `3`, which no square is.

For Theorem 7, let `p > 3` and `p + a` be primes, with `a ≡ 2 (mod 4)`,
`p ∣ a + 1`, and Legendre symbol `(a / p) = -1`. Then `p^x + (p + a)^y`
is not a square for positive natural exponents `x` and `y`. Modulo `p`, the
Legendre-symbol hypothesis forces `y` even, so a difference of squares would
factor `p^x`.

## References

* Shalini Choudhury and Naba Kanta Sarma, *On the Diophantine Equations
  $(p+a)^x + p^y = z^2$ and $(p+a)^x - p^y = z^2$ where $p$ and $p+a$ Are Odd Primes*,
  INTEGERS 26 (2026), Article A87, Corollary 1 (p. 4) and Theorem 7 (pp. 5–7).
  https://math.colgate.edu/~integers/aa87/aa87.pdf
* David M. Burton, *Elementary Number Theory*, 7th ed., McGraw-Hill, 2010,
  §9.1 (the Legendre symbol and the supplementary law for $-1$).
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Corollary 1**: the exponential Diophantine
equation `19^x + 151^y = z^2` has no solution.

Source: Shalini Choudhury and Naba Kanta Sarma, "On the
Diophantine Equations `(p+a)^x + p^y = z^2` and
`(p+a)^x - p^y = z^2` where `p` and `p+a` Are Odd
Primes", Corollary 1.
Proves `Wanted` entry `pow19_add_pow151_ne_sq`. -/
theorem pow19_add_pow151_ne_sq (x y z : ℕ) :
    19 ^ x + 151 ^ y ≠ z ^ 2 := by
  intro h
  have h19 : 19 ^ x % 3 = 1 := by simp [Nat.pow_mod]
  have h151 : 151 ^ y % 3 = 1 := by simp [Nat.pow_mod]
  have hz : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
    rcases (by omega : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2) with hr | hr | hr <;>
      simp [Nat.pow_mod, hr]
  omega

end MetaMathlibExt

namespace MathlibExt.NumberTheory.ExponentialDiophantineWanted

/-- **Theorem 7**: if `p > 3` and `p + a` are odd primes
with `a ≡ 2 (mod 4)`, `a ≡ -1 (mod p)` and `(a/p) = -1`,
then `p^x + (p + a)^y = z^2` has no solution in positive
integers (`z > 0` is automatic and not assumed; `p + a`
is odd because `a` is even and `p` is odd).

Source: Shalini Choudhury and Naba Kanta Sarma, "On the
Diophantine Equations `(p+a)^x + p^y = z^2` and
`(p+a)^x - p^y = z^2` where `p` and `p+a` Are Odd
Primes", INTEGERS 26 (2026), Article A87, Theorem 7 (`integers-2026-A87-thm-7`). -/
theorem pow_add_pow_ne_sq_of_legendreSym (p a : ℕ)
    [Fact p.Prime] (hp3 : 3 < p) (hpa : (p + a).Prime)
    (ha4 : a % 4 = 2) (hap : p ∣ a + 1)
    (hleg : legendreSym p a = -1) (x y z : ℕ) (hx : 0 < x)
    (hy : 0 < y) : p ^ x + (p + a) ^ y ≠ z ^ 2 := by
  intro h
  have hp : p.Prime := Fact.out
  have ha : (a : ZMod p) = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← Nat.cast_add_one, ZMod.natCast_eq_zero_iff]
    exact hap
  have hbase : ((p + a : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_add, ZMod.natCast_self, zero_add, ha]
  have hp4 : p % 4 = 3 := by
    by_contra hne
    apply (legendreSym.eq_neg_one_iff' p).mp hleg
    rw [ha]
    exact ZMod.exists_sq_eq_neg_one_iff.mpr hne
  have hmod : (-1 : ZMod p) ^ y = (z : ZMod p) ^ 2 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) h
    simpa only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, zero_pow (ne_of_gt hx),
      zero_add, ha] using hc
  have hyEven : Even y := by
    obtain he | ho := Nat.even_or_odd y
    · exact he
    · rw [ho.neg_one_pow] at hmod
      exact ((ZMod.exists_sq_eq_neg_one_iff.mp ⟨(z : ZMod p), hmod.trans (pow_two _)⟩) hp4).elim
  obtain ⟨k, hk⟩ := hyEven
  let b := (p + a) ^ k
  have hb : 1 < b := one_lt_pow₀ hpa.one_lt (by omega)
  have hsquares : p ^ x + b ^ 2 = z ^ 2 := by
    rw [hk, ← two_mul, mul_comm 2, pow_mul] at h
    exact h
  have hlt : b < z := by
    by_contra! hz
    have hle := Nat.pow_le_pow_left hz 2
    have hpos := pow_pos hp.pos x
    omega
  have hfactor : (z - b) * (z + b) = p ^ x := by
    rw [mul_comm, ← Nat.pow_two_sub_pow_two, ← hsquares, Nat.add_sub_cancel]
  have hdvd : p ∣ z + b := by
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (hfactor ▸ dvd_mul_left (z + b) (z - b))
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hj
      omega
    exact hj ▸ dvd_pow_self p hj0
  have hsmall : z - b = 1 := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hfactor ▸ dvd_mul_right (z - b) (z + b))
    by_contra hne
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne (hi.trans (pow_zero p))
    have hd : p ∣ (z + b) - (z - b) := Nat.dvd_sub hdvd (hi ▸ dvd_pow_self p hi0)
    have htwo : (z + b) - (z - b) = 2 * b := by omega
    rw [htwo] at hd
    rcases hp.dvd_mul.mp hd with h2 | hb'
    · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) h2
    · have heq := Nat.prime_eq_prime_of_dvd_pow hp hpa hb'
      omega
  have hsum : (1 + (-1) ^ k + (-1) ^ k : ZMod p) = 0 := by
    have hz : z + b = 1 + b + b := by omega
    have hc := (ZMod.natCast_eq_zero_iff (z + b) p).mpr hdvd
    rw [hz, Nat.cast_add, Nat.cast_add, Nat.cast_one, show (b : ZMod p) = (-1) ^ k by
      rw [show b = (p + a) ^ k from rfl, Nat.cast_pow, hbase]] at hc
    exact hc
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at hsum
    have hthree : ((3 : ℕ) : ZMod p) = 0 := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact hsum
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp3)
      ((ZMod.natCast_eq_zero_iff 3 p).mp hthree)
  · simp [ho.neg_one_pow] at hsum

end MathlibExt.NumberTheory.ExponentialDiophantineWanted
