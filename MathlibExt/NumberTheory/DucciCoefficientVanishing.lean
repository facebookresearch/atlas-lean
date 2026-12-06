/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DucciSequence
import Mathlib.Algebra.Polynomial.Expand

/-!
# Vanishing of Ducci coefficients

For prime `p`, if `n = p ^ k * n1` with `n1 ≥ 2` and `c ≥ 1`, the Ducci coefficient
at step `c * p ^ k` vanishes modulo `p` at every position `1 ≤ s ≤ n` other than
`b * p ^ k + 1` for `0 ≤ b < n1`. In characteristic `p`, Frobenius rewrites
`(X + 1) ^ (c * p ^ k)` as a polynomial in `X ^ (p ^ k)`, so its coefficients
at exponents not divisible by `p ^ k` vanish.

## References

* Mark L. Lewis and Shannon M. Tefft, *The Maximum Length for Ducci Sequences on
  ℤₘⁿ when n is Even*,
  [INTEGERS 26 (2026), Article A17](https://math.colgate.edu/~integers/aa17/aa17.pdf),
  pp. 1–20, Lemma 3 (p. 9).
* The polynomial expansion argument also appears in `ducciCoeff_reduce_mod` in
  `MathlibExt.NumberTheory.DucciCoefficientReduction`.
-/

set_option autoImplicit false

public section

namespace MathlibExt.NumberTheory.DucciWanted

open Polynomial in
-- Keep the source's bounds on `n1` and `c`; the support argument does not need them.
set_option linter.unusedVariables false in
/-- **Vanishing of Ducci coefficients modulo $p$.** For integers $N \ge 1$, $r \ge 0$ and $s \ge 1$
write $a^{(N)}_{r,s} = \sum_{0 \le j \le r,\ j \equiv s - 1 \ (\mathrm{mod}\ N)} \binom{r}{j}$ for
the Ducci coefficients of length $N$. Let $p$ be a prime, let $k \ge 0$ and $n_1 \ge 2$ be
integers, and let $n = p^k n_1$. Let $c \ge 1$, and let $s$ be an integer with $1 \le s \le n$
that is not of the form $b\,p^k + 1$ with $0 \le b < n_1$. Then
$a^{(n)}_{c p^k, s} \equiv 0 \pmod{p}$.

Source: Mark L. Lewis and Shannon M. Tefft, "The Maximum
Length for Ducci Sequences on `ℤ_m^n` when `n` is Even",
Lemma 3. -/
theorem ducciCoeff_vanish_mod (p k n1 c s : ℕ)
    (hp : p.Prime) (hn1 : 2 ≤ n1) (hc : 1 ≤ c)
    (hs1 : 1 ≤ s) (hs2 : s ≤ p ^ k * n1)
    (hs : ¬ ∃ b : ℕ, b < n1 ∧ s = b * p ^ k + 1) :
    ((ducciCoeff (p ^ k * n1) (c * p ^ k) s : ℤ) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let q := p ^ k
  have hq : 0 < q := pow_pos hp.pos _
  have hslt : s - 1 < q * n1 := by
    change s - 1 < p ^ k * n1
    omega
  have hsndvd : ¬ q ∣ s - 1 := by
    rintro ⟨b, hb⟩
    have hblt : b < n1 := Nat.lt_of_mul_lt_mul_left (hb ▸ hslt)
    exact hs ⟨b, hblt, by rw [Nat.mul_comm b q, ← hb, Nat.sub_add_cancel hs1]⟩
  have hexpand : (X + 1 : (ZMod p)[X]) ^ (c * q) =
      expand (ZMod p) q ((X + 1) ^ c) := by
    simp [q, Nat.mul_comm c, pow_mul, add_pow_char_pow]
  rw [Int.cast_natCast, ducciCoeff_eq_sum, Nat.cast_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hmod : j ≡ s - 1 [MOD q] :=
    Nat.ModEq.of_dvd (dvd_mul_right q n1) (Finset.mem_filter.mp hj).2
  have hjndvd : ¬ q ∣ j := fun hdvd =>
    hsndvd (Nat.dvd_of_mod_eq_zero (hmod ▸ Nat.mod_eq_zero_of_dvd hdvd))
  rw [← coeff_X_add_one_pow, hexpand, coeff_expand hq]
  simp [hjndvd]

end MathlibExt.NumberTheory.DucciWanted
