/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fermat factoring of RSA moduli with close primes

Let a textbook RSA key (`Cslib.Crypto.PublicKey.RSA.Key`) have distinct primes `p` and `q` and
modulus `N = p * q`. Then, with real square roots,
`0 < (p + q) / 2 - √N < (p - q) ^ 2 / (8 * √N)`. This is de Weger's lemma
`0 < p + q - 2 * √N < (p - q) ^ 2 / (4 * √N)`, halved; it follows from
`(p - q) ^ 2 = (p + q - 2 * √N) * (p + q + 2 * √N)` and `p + q + 2 * √N > 4 * √N`.

If moreover `p` and `q` are odd and `|p - q| < 2 * N ^ (1 / 4)`, with the real fourth root, then
`(p - q) ^ 2 < 4 * √N`, so the integer `(p + q) / 2` lies strictly between `√N` and `√N + 1 / 2`,
and it equals `A = ⌈√N⌉`. Then `X ^ 2 - 2 * A * X + N = (X - p) * (X - q)`, whose roots are `p`
and `q`.

`fermatFactor` is the first step of Fermat's method: on a natural number `M` it computes
`A = ⌈√M⌉` and `b = ⌊√(A ^ 2 - M)⌋` with the integer square root `Nat.sqrt`, and outputs
`(A - b, A + b)`. On the modulus of a key as above it outputs `(min p q, max p q)`. So for every
distribution `gen` of RSA keys whose support contains only keys with odd primes `p` and `q` and
`|p - q| < 2 * N ^ (1 / 4)`, and every nonempty finite type of coins, the algorithm that outputs
`fermatFactor N` on `N` and ignores its coins wins the factoring experiment `factorGame gen` with
probability `1` (`fermat_factoring_close_primes`).

Neither hypothesis of the second paragraph can be dropped. For the primes `2` and `3`,
`|p - q| = 1 < 2 * 6 ^ (1 / 4)`, but `(p + q) / 2 = 5 / 2` is no integer. For the odd primes `3`
and `11`, `⌈√33⌉ = 6` while `(p + q) / 2 = 7`, and `fermatFactor 33 = (5, 7)` does not factor `33`.

The source's Section 3 runs Fermat's method on `4 * N = x ^ 2 - y ^ 2`, trying
`x = ⌈2 * √N⌉, ⌈2 * √N⌉ + 1, ...`, which needs no parity hypothesis; starting from `A = ⌈√N⌉`
as here needs `p` and `q` odd. The source counts the values it tries, at most `c ^ 2 / 4` when
`|p - q| < c * N ^ (1 / 4)`, and calls factoring trivial when `c` is a small constant; running time
is not treated here.

## References

* B. de Weger, *Cryptanalysis of RSA with Small Prime Difference*, Applicable Algebra in
  Engineering, Communication and Computing 13 (2002), 17–28, Sections 2 and 3.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

open Polynomial Cslib.Crypto.PublicKey.Assumptions

-- The first step of Fermat's method on a natural number `M`: with `A = ⌈√M⌉`, computed from the
-- integer square root `Nat.sqrt M = ⌊√M⌋`, and `b = ⌊√(A ^ 2 - M)⌋`, output `(A - b, A + b)`.
def fermatFactor (M : ℕ) : ℕ × ℕ :=
  let A := if Nat.sqrt M * Nat.sqrt M = M then Nat.sqrt M else Nat.sqrt M + 1
  let b := Nat.sqrt (A ^ 2 - M)
  (A - b, A + b)

-- `⌈√M⌉` is `Nat.sqrt M` when `M` is a perfect square and `Nat.sqrt M + 1` otherwise.
theorem ceil_sqrt_natCast_eq_ite (M : ℕ) :
    ⌈√(M : ℝ)⌉₊ = if Nat.sqrt M * Nat.sqrt M = M then Nat.sqrt M else Nat.sqrt M + 1 := by
  split_ifs with h
  · have hM : (M : ℝ) = (Nat.sqrt M : ℝ) * (Nat.sqrt M : ℝ) := by exact_mod_cast h.symm
    rw [hM, Real.sqrt_mul_self (Nat.cast_nonneg _), Nat.ceil_natCast]
  · rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero _), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, Real.real_sqrt_le_nat_sqrt_succ⟩
    rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    have hlt : Nat.sqrt M ^ 2 < M := lt_of_le_of_ne (Nat.sqrt_le' M) (by rwa [sq])
    exact_mod_cast hlt

-- de Weger's lemma, halved, for positive reals `p ≠ q`:
-- `0 < (p + q) / 2 - √(p * q) < (p - q) ^ 2 / (8 * √(p * q))`.
theorem add_div_two_sub_sqrt_mul_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    0 < (p + q) / 2 - √(p * q) ∧ (p + q) / 2 - √(p * q) < (p - q) ^ 2 / (8 * √(p * q)) := by
  set s := √(p * q)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hss : s * s = p * q := Real.mul_self_sqrt (mul_pos hp hq).le
  have hd : 0 < (p - q) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hpq)).symm
  -- `(p - q) ^ 2 = (p + q - 2 * s) * (p + q + 2 * s)`, and the second factor is positive
  have hfac : (p - q) ^ 2 = (p + q - 2 * s) * (p + q + 2 * s) := by linear_combination 4 * hss
  have hpos : 0 < p + q - 2 * s := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity : 0 ≤ p + q + 2 * s)
    linarith
  refine ⟨by linarith, ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have hsq : (p - q) ^ 2 - ((p + q) / 2 - s) * (8 * s) = (p + q - 2 * s) ^ 2 := by
    linear_combination hfac
  nlinarith [pow_pos hpos 2]

-- On `a * (a + 2 * d)`, the first step of Fermat's method from `A = a + d` finds `b = d`, since
-- `A ^ 2 - a * (a + 2 * d) = d ^ 2`.
theorem sqrt_add_sq_sub_mul (a d : ℕ) : Nat.sqrt ((a + d) ^ 2 - a * (a + 2 * d)) = d := by
  rw [show (a + d) ^ 2 = a * (a + 2 * d) + d ^ 2 by ring, Nat.add_sub_cancel_left, Nat.sqrt_eq']

namespace Key

variable (key : Key)

-- For an RSA key with primes `p`, `q` and modulus `N`:
-- `0 < (p + q) / 2 - √N < (p - q) ^ 2 / (8 * √N)`.
theorem add_div_two_sub_sqrt_n_bounds :
    0 < ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) ∧
      ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) <
        ((key.p : ℝ) - key.q) ^ 2 / (8 * √(key.n : ℝ)) := by
  rw [n, Nat.cast_mul]
  exact add_div_two_sub_sqrt_mul_bounds (by exact_mod_cast key.hp.pos)
    (by exact_mod_cast key.hq.pos) (by exact_mod_cast key.hpq)

-- For an RSA key with odd primes `p`, `q` and modulus `N` with `|p - q| < 2 * N ^ (1 / 4)`:
-- `2 * ⌈√N⌉ = p + q`.
theorem two_mul_ceil_sqrt_n_eq (hp : Odd key.p) (hq : Odd key.q)
    (hclose : |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)) :
    2 * ⌈√(key.n : ℝ)⌉₊ = key.p + key.q := by
  obtain ⟨hlow, hup⟩ := key.add_div_two_sub_sqrt_n_bounds
  have hN : (0 : ℝ) ≤ key.n := Nat.cast_nonneg _
  have hs : 0 < √(key.n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast key.n_pos)
  -- `(p - q) ^ 2 < 4 * √N`, since `(N ^ (1 / 4)) ^ 2 = √N`
  have hfourth : ((key.n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(key.n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN, Real.sqrt_eq_rpow]
    norm_num
  have hsq : ((key.p : ℝ) - key.q) ^ 2 < 4 * √(key.n : ℝ) := by
    have := pow_lt_pow_left₀ hclose (abs_nonneg _) two_ne_zero
    rw [sq_abs, mul_pow, hfourth] at this
    linarith
  -- so `(p + q) / 2 - √N < 1 / 2`
  have hhalf : ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) < 1 / 2 := by
    refine hup.trans ?_
    rw [div_lt_iff₀ (by positivity)]
    linarith
  -- and the natural number `m = (p + q) / 2` is `⌈√N⌉`
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  have hm : ((i + j + 1 : ℕ) : ℝ) = ((key.p : ℝ) + key.q) / 2 := by
    rw [hi, hj]
    push_cast
    ring
  have hceil : ⌈√(key.n : ℝ)⌉₊ = i + j + 1 := by
    rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero _), Nat.add_sub_cancel]
    constructor
    · have : ((i + j : ℕ) : ℝ) = ((i + j + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [this, hm]
      linarith
    · rw [hm]
      linarith
  rw [hceil, hi, hj]
  ring

-- For an RSA key with primes `p`, `q` and modulus `N`, and a natural number `A` with
-- `2 * A = p + q`: the roots of `X ^ 2 - 2 * A * X + N` in `ℤ` are `p` and `q`.
theorem roots_eq_of_two_mul_eq {A : ℕ} (hA : 2 * A = key.p + key.q) :
    (X ^ 2 - C (2 * (A : ℤ)) * X + C (key.n : ℤ)).roots = {(key.p : ℤ), (key.q : ℤ)} := by
  have hpoly : (X ^ 2 - C (2 * (A : ℤ)) * X + C (key.n : ℤ) : ℤ[X]) =
      (X - C (key.p : ℤ)) * (X - C (key.q : ℤ)) := by
    rw [show (2 * (A : ℤ)) = (key.p : ℤ) + key.q by exact_mod_cast hA, n, Nat.cast_mul, C_add,
      C_mul]
    ring
  rw [hpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C, Multiset.singleton_add, Multiset.insert_eq_cons]

-- For an RSA key with primes `p`, `q` and modulus `N` with `2 * ⌈√N⌉ = p + q`: the first step of
-- Fermat's method outputs `(min p q, max p q)` on `N`.
theorem fermatFactor_n_eq (h : 2 * ⌈√(key.n : ℝ)⌉₊ = key.p + key.q) :
    fermatFactor key.n = (min key.p key.q, max key.p key.q) := by
  have hA : (if Nat.sqrt key.n * Nat.sqrt key.n = key.n then Nat.sqrt key.n
      else Nat.sqrt key.n + 1) = ⌈√(key.n : ℝ)⌉₊ := (ceil_sqrt_natCast_eq_ite _).symm
  simp only [fermatFactor, hA]
  rcases lt_or_gt_of_ne key.hpq with hlt | hlt
  · -- `q = p + 2 * d` and `A = p + d`
    obtain ⟨d, hd⟩ : ∃ d, ⌈√(key.n : ℝ)⌉₊ = key.p + d := ⟨⌈√(key.n : ℝ)⌉₊ - key.p, by omega⟩
    have hb : Nat.sqrt (⌈√(key.n : ℝ)⌉₊ ^ 2 - key.n) = d := by
      rw [hd, n, show key.q = key.p + 2 * d by omega]
      exact sqrt_add_sq_sub_mul _ _
    rw [hb, min_eq_left hlt.le, max_eq_right hlt.le]
    ext <;> simp only <;> omega
  · -- `p = q + 2 * d` and `A = q + d`
    obtain ⟨d, hd⟩ : ∃ d, ⌈√(key.n : ℝ)⌉₊ = key.q + d := ⟨⌈√(key.n : ℝ)⌉₊ - key.q, by omega⟩
    have hb : Nat.sqrt (⌈√(key.n : ℝ)⌉₊ ^ 2 - key.n) = d := by
      rw [hd, n, Nat.mul_comm key.p key.q, show key.p = key.q + 2 * d by omega]
      exact sqrt_add_sq_sub_mul _ _
    rw [hb, min_eq_right hlt.le, max_eq_left hlt.le]
    ext <;> simp only <;> omega

end Key

-- For a distribution of RSA keys whose support contains only keys with odd primes `p`, `q` and
-- `|p - q| < 2 * N ^ (1 / 4)`, the factoring experiment with the algorithm that outputs
-- `fermatFactor N` on `N` and ignores its coins always outputs `true`.
theorem factorGame_fermatFactor {S : Type*} [Fintype S] [Nonempty S] (gen : PMF Key)
    (hgen : ∀ key ∈ gen.support, Odd key.p ∧ Odd key.q ∧
      |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)) :
    factorGame gen (fun N (_ : S) => fermatFactor N) = PMF.pure true := by
  -- the algorithm factors the modulus of every key in the support
  have hwin : ∀ key ∈ gen.support, IsFactorization key.n (fermatFactor key.n) := by
    intro key hkey
    obtain ⟨hp, hq, hclose⟩ := hgen key hkey
    rw [key.fermatFactor_n_eq (key.two_mul_ceil_sqrt_n_eq hp hq hclose)]
    exact ⟨by rw [min_mul_max, Key.n], lt_min key.hp.one_lt key.hq.one_lt,
      lt_max_of_lt_left key.hp.one_lt⟩
  calc factorGame gen (fun N (_ : S) => fermatFactor N)
      = gen.bind fun _ => PMF.pure true := by
        ext b
        rw [factorGame, PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun key => ?_
        by_cases hkey : key ∈ gen.support
        · simp only [hwin key hkey, decide_true]
          rw [show (fun _ : S => true) = Function.const S true from rfl, PMF.map_const]
        · rw [(PMF.apply_eq_zero_iff gen key).mpr hkey, zero_mul, zero_mul]
    _ = PMF.pure true := PMF.bind_const _ _

/-- **Fermat factoring of RSA moduli with close primes.** For every RSA key with distinct primes
$p$ and $q$ and modulus $N = pq$,
$0 < \frac{p + q}{2} - \sqrt{N} < \frac{(p - q)^2}{8 \sqrt{N}}$, with the real square root.
If moreover $p$ and $q$ are odd and $|p - q| < 2 N^{1/4}$, with the real fourth root, then
$A = \lceil \sqrt{N} \rceil$ equals $\frac{p + q}{2}$, the roots of $X^2 - 2AX + N$ in
$\mathbb{Z}$, counted with multiplicity, are $p$ and $q$, and $F(N) = (\min(p, q), \max(p, q))$.
Here $F$ is the first step of Fermat's method: it maps a natural number $M$ to
$(A_M - b_M, A_M + b_M)$, where $A_M = \lceil \sqrt{M} \rceil$ and
$b_M = \lfloor \sqrt{A_M^2 - M} \rfloor$. Consequently, for every nonempty finite type of coins
and every distribution of RSA keys whose support contains only keys with odd primes $p$ and $q$
and $|p - q| < 2 N^{1/4}$, the algorithm that outputs $F(N)$ on input $N$ and ignores its coins
wins the factoring experiment for that distribution with probability $1$: the experiment
outputs $1$ with probability $1$.

Source: B. de Weger, *Cryptanalysis of RSA with Small Prime Difference*, Applicable Algebra in
Engineering, Communication and Computing 13 (2002), 17–28, Sections 2 and 3. -/
theorem fermat_factoring_close_primes {S : Type*} [Fintype S] [Nonempty S] :
    (∀ key : Key, 0 < ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) ∧
      ((key.p : ℝ) + key.q) / 2 - √(key.n : ℝ) < ((key.p : ℝ) - key.q) ^ 2 / (8 * √(key.n : ℝ))) ∧
    (∀ key : Key, Odd key.p → Odd key.q →
      |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ) →
        (⌈√(key.n : ℝ)⌉₊ : ℝ) = ((key.p : ℝ) + key.q) / 2 ∧
        (X ^ 2 - C (2 * (⌈√(key.n : ℝ)⌉₊ : ℤ)) * X + C (key.n : ℤ)).roots =
          {(key.p : ℤ), (key.q : ℤ)} ∧
        fermatFactor key.n = (min key.p key.q, max key.p key.q)) ∧
    ∀ gen : PMF Key, (∀ key ∈ gen.support, Odd key.p ∧ Odd key.q ∧
      |(key.p : ℝ) - key.q| < 2 * (key.n : ℝ) ^ (1 / 4 : ℝ)) →
        factorGame gen (fun N (_ : S) => fermatFactor N) = PMF.pure true := by
  refine ⟨Key.add_div_two_sub_sqrt_n_bounds, fun key hp hq hclose => ?_, factorGame_fermatFactor⟩
  have h := key.two_mul_ceil_sqrt_n_eq hp hq hclose
  refine ⟨?_, key.roots_eq_of_two_mul_eq h, key.fermatFactor_n_eq h⟩
  have : (2 : ℝ) * ⌈√(key.n : ℝ)⌉₊ = key.p + key.q := by exact_mod_cast h
  linarith

end Cslib.Crypto.PublicKey.RSA
