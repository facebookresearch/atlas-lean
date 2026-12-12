/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Fermat
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import MathlibExt.NumberTheory.ProthTheorem

/-!
# Pépin's criterion at a prescribed Jacobi nonresidue

## References

* Keith Conrad, [*Fermat numbers and their factors*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermat-numbers-and-factors.pdf),
  §3, Remark 3.2, p. 3.
-/

namespace Nat

/-- **Pépin's test at a prescribed base.** Let $F_n=2^{2^n}+1$ and take an integer $a$ whose
Jacobi symbol modulo $F_n$ is $-1$. Then $F_n$ is prime if and only if
$a^{(F_n-1)/2}\equiv-1\pmod{F_n}$.

Source: K. Conrad, [*Fermat numbers and their
factors*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermat-numbers-and-factors.pdf), §3,
Remark 3.2, p. 3 (for $n\ge1$ and odd primes $q$ with Legendre symbol $(F_n/q)=-1$).
The criterion above for all natural indices, including $n=0$, and integer bases of Jacobi
symbol $-1$ is derived here from Euler's criterion and Proth's theorem. -/
public theorem fermatNumber_prime_iff_pepin_base (n : ℕ) (a : ℤ)
    (ha : jacobiSym a (fermatNumber n) = -1) :
    (fermatNumber n).Prime ↔ (a : ZMod (fermatNumber n)) ^ ((fermatNumber n - 1) / 2) = -1 := by
  constructor
  · intro hp
    have : Fact (fermatNumber n).Prime := ⟨hp⟩
    have h := legendreSym.eq_pow (fermatNumber n) a
    rw [jacobiSym.legendreSym.to_jacobiSym, ha] at h
    obtain ⟨t, ht⟩ := odd_fermatNumber n
    rw [show (fermatNumber n - 1) / 2 = fermatNumber n / 2 by omega]
    simpa only [Int.cast_neg, Int.cast_one] using h.symm
  · intro h
    exact (MetaMathlibExt.proth_theorem 1 (2 ^ n) (fermatNumber n) (by decide)
      (one_lt_pow₀ (by decide) (pow_ne_zero n two_ne_zero)) (by simp [fermatNumber])).mpr ⟨a, h⟩

end Nat
