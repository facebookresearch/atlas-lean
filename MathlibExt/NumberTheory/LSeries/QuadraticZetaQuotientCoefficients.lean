/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletCharacter.QuadraticCharacterAux
public import MathlibExt.NumberTheory.DirichletCharacter.QuadraticDirichletCharacter
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Coefficients of `ζ_K(s)/ζ(2s)` for a quadratic field

For a fundamental discriminant `D`, let `χ_D(n) = (D/n)` be the Kronecker symbol and
`ν_D = |μ| ⋆ χ_D` the Dirichlet convolution of the absolute value of the Möbius function with
`χ_D`. Then `ν_D` is multiplicative, `ν_D(p^k) = χ_D(p)^{k-1} (1 + χ_D(p))` for `k ≥ 1`, every
`ν_D(n)` is a nonnegative integer, and for `Re s > 1` its L-series is the Euler product
`∏_p (1 + p^{-s}) / (1 - χ_D(p) p^{-s})`. With `ζ_K(s) = ζ(s) L(s, χ_D)`, that product is
`ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2)), so `ν_D(n)` is the coefficient Oesterlé writes `ν_n` (§1.4 b)).
This file does not prove that identification.

## Proof

`|μ|` and `χ_D` are multiplicative, so `ν_D` is; at `p^k` only the divisors `1` and `p` contribute,
giving `χ_D(p)^k + χ_D(p)^{k-1}`. The Euler product comes from Mathlib's
`ArithmeticFunction.IsMultiplicative.eulerProduct_tprod`, with the local factor
`∑_k ν_D(p^k) x^k = (1 + x)/(1 - χ_D(p) x)` summed as a geometric series.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.2) and §1.4 b) (p. 312).
-/

@[expose] public section

namespace MetaMathlibExt

open ArithmeticFunction Complex

namespace QuadraticZetaQuotient

-- The Kronecker symbol `n ↦ (D/n)` as an arithmetic function, with value `0` at `0`. Neither main
-- nor Mathlib packages it as an `ArithmeticFunction`.
private noncomputable def kroneckerArith (D : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else kroneckerSym D n, by simp⟩

-- The absolute value `|μ|` of the Möbius function, as an arithmetic function. Mathlib has the
-- values (`ArithmeticFunction.abs_moebius`) but no arithmetic function for `|μ|`.
private noncomputable def absMoebius : ArithmeticFunction ℤ :=
  ⟨fun n => |moebius n|, by simp⟩

-- `ν_D = |μ| ⋆ χ_D`, the coefficients of `ζ_K(s)/ζ(2s)` for the quadratic field of discriminant
-- `D`; it appears in the statement of `MetaMathlibExt.quadraticZetaQuotient_coefficients`.
noncomputable def nu (D : ℤ) : ArithmeticFunction ℤ :=
  HMul.hMul (α := ArithmeticFunction ℤ) (β := ArithmeticFunction ℤ)
    ⟨fun n => |moebius n|, by simp⟩ ⟨fun n => if n = 0 then 0 else kroneckerSym D n, by simp⟩

private theorem nu_eq (D : ℤ) : nu D = absMoebius * kroneckerArith D := rfl

-- A fundamental discriminant is not `-1`.
private theorem ne_neg_one_of_isFundamental {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    D ≠ -1 := by
  rcases hD with ⟨-, h⟩ | ⟨m, rfl, -, -⟩ <;> omega

private theorem kroneckerArith_apply {D : ℤ} {n : ℕ} (hn : n ≠ 0) :
    kroneckerArith D n = kroneckerSym D n := by
  simp [kroneckerArith, hn]

private theorem isMultiplicative_kroneckerArith {D : ℤ} (hD : D ≠ -1) :
    (kroneckerArith D).IsMultiplicative := by
  refine ⟨by simp [kroneckerArith, kroneckerSym_one], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [kroneckerArith, hm]
  by_cases hn : n = 0
  · simp [kroneckerArith, hn]
  rw [kroneckerArith_apply (mul_ne_zero hm hn), kroneckerArith_apply hm, kroneckerArith_apply hn,
    kroneckerSym_mul D hD]

private theorem isMultiplicative_absMoebius : absMoebius.IsMultiplicative := by
  refine ⟨by simp [absMoebius], fun {m n} h => ?_⟩
  change |moebius (m * n)| = |moebius m| * |moebius n|
  rw [isMultiplicative_moebius.map_mul_of_coprime h, abs_mul]

-- `ν_D` is multiplicative.
private theorem isMultiplicative_nu {D : ℤ} (hD : D ≠ -1) : (nu D).IsMultiplicative :=
  nu_eq D ▸ isMultiplicative_absMoebius.mul (isMultiplicative_kroneckerArith hD)

private theorem kroneckerSym_pow {D : ℤ} (hD : D ≠ -1) (p k : ℕ) :
    kroneckerSym D (p ^ k) = kroneckerSym D p ^ k := by
  induction k with
  | zero => simp [kroneckerSym_one]
  | succ k ih => rw [pow_succ, kroneckerSym_mul D hD, ih, pow_succ]

private theorem absMoebius_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    absMoebius (p ^ i) = if i ≤ 1 then 1 else 0 := by
  change |moebius (p ^ i)| = _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  rw [moebius_apply_prime_pow hp hi.ne']
  rcases Nat.lt_or_ge i 2 with h | h
  · have : i = 1 := by omega
    simp [this]
  · simp [show i ≠ 1 by omega, show ¬ i ≤ 1 by omega]

-- `ν_D(p^k) = χ_D(p)^k + χ_D(p)^{k-1}` for `k ≥ 1`.
private theorem nu_prime_pow {D : ℤ} (hD : D ≠ -1) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    nu D (p ^ k) = kroneckerSym D p ^ (k - 1) * (1 + kroneckerSym D p) := by
  rw [nu_eq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => absMoebius a * kroneckerArith D b),
    Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ i ∈ Finset.range (k + 1), absMoebius (p ^ i) * kroneckerArith D (p ^ k / p ^ i) =
      if i ≤ 1 then kroneckerSym D p ^ (k - i) else 0 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [absMoebius_prime_pow hp, Nat.pow_div hik hp.pos,
      kroneckerArith_apply (pow_ne_zero _ hp.ne_zero), kroneckerSym_pow hD]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (k + 1)).filter (fun i => i ≤ 1) = {0, 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_pair (by norm_num), Nat.sub_zero]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

-- `χ_D(p) ∈ {-1, 0, 1}` for a prime `p`.
private theorem kroneckerSym_prime_values (D : ℤ) {p : ℕ} (hp : p.Prime) :
    kroneckerSym D p = 0 ∨ kroneckerSym D p = 1 ∨ kroneckerSym D p = -1 := by
  rw [kroneckerSym_prime D p hp, kroneckerAtPrime]
  split_ifs with h2
  · simp only [kroneckerAtTwo]; split_ifs <;> simp
  · have : Fact p.Prime := ⟨hp⟩
    by_cases h0 : ((D : ZMod p)) = 0
    · left; exact (legendreSym.eq_zero_iff p D).2 h0
    · right; exact legendreSym.eq_one_or_neg_one p h0

private theorem nu_prime_pow_nonneg {D : ℤ} (hD : D ≠ -1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ nu D (p ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, (isMultiplicative_nu hD).map_one]; exact zero_le_one
  rw [nu_prime_pow hD hp hk]
  rcases kroneckerSym_prime_values D hp with h | h | h <;> rw [h]
  · rcases Nat.eq_zero_or_pos (k - 1) with h' | h'
    · simp [h']
    · simp [zero_pow h'.ne']
  · norm_num
  · norm_num

-- Every `ν_D(n)` is a nonnegative integer.
private theorem nu_nonneg {D : ℤ} (hD : D ≠ -1) (n : ℕ) : 0 ≤ nu D n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [(isMultiplicative_nu hD).multiplicative_factorization (nu D) hn, Finsupp.prod]
  exact Finset.prod_nonneg fun p hp =>
    nu_prime_pow_nonneg hD (Nat.prime_of_mem_primeFactors (by simpa using hp)) _

private theorem abs_kroneckerSym_le_one (D : ℤ) {n : ℕ} (hD : D ≠ -1) (hn : n ≠ 0) :
    |kroneckerSym D n| ≤ 1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [kroneckerSym_pow hD, abs_pow]
    rcases kroneckerSym_prime_values D hp with h | h | h <;> rw [h] <;>
      simp [zero_pow hk.ne']
  | zero => exact absurd rfl hn
  | one => simp [kroneckerSym_one]
  | coprime a b ha hb _ iha ihb =>
    rw [kroneckerSym_mul D hD, abs_mul]
    calc |kroneckerSym D a| * |kroneckerSym D b| ≤ 1 * 1 :=
          mul_le_mul (iha (by omega)) (ihb (by omega)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private theorem norm_kroneckerArith_le (D : ℤ) (hD : D ≠ -1) (n : ℕ) :
    ‖((kroneckerArith D n : ℤ) : ℂ)‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [kroneckerArith_apply hn, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast abs_kroneckerSym_le_one D hD hn

private theorem norm_absMoebius_le (n : ℕ) : ‖((absMoebius n : ℤ) : ℂ)‖ ≤ 1 := by
  change ‖((|moebius n| : ℤ) : ℂ)‖ ≤ 1
  rw [Complex.norm_intCast, ← Int.cast_abs, abs_abs]
  exact_mod_cast abs_moebius_le_one

private theorem lseriesSummable_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable f s :=
  LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n hn => by simpa using hf n⟩

-- `ν_D` as a complex arithmetic function.
private noncomputable def nuC (D : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => (nu D n : ℂ), by simp⟩

private noncomputable def absMoebiusC : ArithmeticFunction ℂ :=
  ⟨fun n => (absMoebius n : ℂ), by simp⟩

private noncomputable def kroneckerArithC (D : ℤ) : ArithmeticFunction ℂ :=
  ⟨fun n => (kroneckerArith D n : ℂ), by simp⟩

private theorem nuC_eq_mul (D : ℤ) : nuC D = absMoebiusC * kroneckerArithC D := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  simp [nuC, absMoebiusC, kroneckerArithC, nu_eq, ArithmeticFunction.mul_apply]

private theorem lseriesSummable_nu {D : ℤ} (hD : D ≠ -1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (nu D n : ℂ)) s := by
  have h := ArithmeticFunction.LSeriesSummable_mul (f := absMoebiusC) (g := kroneckerArithC D)
    (lseriesSummable_of_norm_le_one norm_absMoebius_le hs)
    (lseriesSummable_of_norm_le_one (norm_kroneckerArith_le D hD) hs)
  rw [← nuC_eq_mul] at h
  exact h

-- `n ↦ ν_D(n) n^{-s}` as a complex arithmetic function.
private noncomputable def nuTerm (D : ℤ) (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (nu D n : ℂ) * (n : ℂ) ^ (-s), by simp⟩

private theorem nuTerm_apply {D : ℤ} {s : ℂ} {n : ℕ} (hn : n ≠ 0) :
    nuTerm D s n = (nu D n : ℂ) * (n : ℂ) ^ (-s) := by
  simp [nuTerm, hn]

private theorem isMultiplicative_nuTerm {D : ℤ} (hD : D ≠ -1) (s : ℂ) :
    (nuTerm D s).IsMultiplicative := by
  refine ⟨by simp [nuTerm, (isMultiplicative_nu hD).map_one], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · simp [nuTerm, hm]
  by_cases hn : n = 0
  · simp [nuTerm, hn]
  rw [nuTerm_apply (mul_ne_zero hm hn), nuTerm_apply hm, nuTerm_apply hn,
    (isMultiplicative_nu hD).map_mul_of_coprime h, Nat.cast_mul,
    natCast_mul_natCast_cpow, Int.cast_mul]
  ring

private theorem term_eq_nuTerm (D : ℤ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (nu D n : ℂ)) s n = nuTerm D s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [nuTerm]
  rw [LSeries.term_of_ne_zero hn, nuTerm_apply hn, cpow_neg, div_eq_mul_inv]

-- `(p^k)^s = (p^s)^k` for natural numbers `p`, `k`.
private theorem natCast_pow_cpow (p k : ℕ) (s : ℂ) :
    (((p ^ k : ℕ)) : ℂ) ^ s = ((p : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow (p ^ k) p s, ih, pow_succ]

-- The local factor: `∑_k ν_D(p^k) x^k = (1 + x)/(1 - χ x)` for `‖x‖ < 1`, `|χ| ≤ 1`.
private theorem hasSum_local_factor {c x : ℂ} (hx : ‖c * x‖ < 1)
    (a : ℕ → ℂ) (ha0 : a 0 = 1) (ha : ∀ k, 1 ≤ k → a k = c ^ (k - 1) * (1 + c)) :
    HasSum (fun k => a k * x ^ k) ((1 + x) / (1 - c * x)) := by
  have hg := hasSum_geometric_of_norm_lt_one hx
  have hne : 1 - c * x ≠ 0 := fun h => by
    have : c * x = 1 := by linear_combination -h
    rw [this, norm_one] at hx; exact lt_irrefl _ hx
  have hshift : HasSum (fun k => a (k + 1) * x ^ (k + 1)) (x * (1 + c) * (1 - c * x)⁻¹) := by
    have := (hg.mul_left (x * (1 + c)))
    refine this.congr_fun fun k => ?_
    rw [ha (k + 1) (by omega), Nat.add_sub_cancel]
    ring
  refine (hasSum_nat_add_iff' 1).1 ?_
  rw [Finset.sum_range_one, ha0, pow_zero, one_mul]
  convert hshift using 1
  rw [div_eq_mul_inv]
  linear_combination (mul_inv_cancel₀ hne)

end QuadraticZetaQuotient

open QuadraticZetaQuotient

/-- **Coefficients of `ζ_K(s)/ζ(2s)` for a quadratic field.** Let `D` be a fundamental
discriminant, let `χ_D(n) = (D/n)` be the Kronecker symbol, and let `ν_D = |μ| ⋆ χ_D` be the
Dirichlet convolution of the absolute value of the Möbius function with `χ_D`. Then `ν_D` is
multiplicative; for every prime `p` and `k ≥ 1`,
$$\nu_D(p^k) = \chi_D(p)^{k-1}\bigl(1 + \chi_D(p)\bigr);$$
every `ν_D(n)` is a nonnegative integer; and for `Re s > 1`,
$$\sum_{n \ge 1} \nu_D(n)\, n^{-s} = \prod_p \frac{1 + p^{-s}}{1 - \chi_D(p)\, p^{-s}}.$$

Here `χ_D` is main's Kronecker symbol `MetaMathlibExt.kroneckerSym D` (which
`MetaMathlibExt.quadraticDirichletCharacter` identifies with the quadratic Dirichlet character of
`D` on the natural numbers), `ν_D` is `MetaMathlibExt.QuadraticZetaQuotient.nu D`, the
convolution of `n ↦ |μ(n)|` with `n ↦ χ_D(n)` (`0` at `0`), and the product runs over
`Nat.Primes`. With the factorization `ζ_K(s) = ζ(s) L(s, χ_D)`, the Euler product is
`ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2)), so `ν_D(n)` is the `n`-th coefficient of `ζ_K(s)/ζ(2s)`; that
identification is not part of this statement.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.2) and §1.4 b) (p. 312). -/
theorem quadraticZetaQuotient_coefficients {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    (nu D).IsMultiplicative ∧
      (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
        nu D (p ^ k) = kroneckerSym D p ^ (k - 1) * (1 + kroneckerSym D p)) ∧
      (∀ n : ℕ, 0 ≤ nu D n) ∧
      (∀ s : ℂ, 1 < s.re →
        LSeries (fun n => (nu D n : ℂ)) s =
          ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-s)) /
            (1 - (kroneckerSym D p : ℂ) * ((p : ℕ) : ℂ) ^ (-s))) := by
  have hD1 := ne_neg_one_of_isFundamental hD
  refine ⟨isMultiplicative_nu hD1, fun p hp k hk => nu_prime_pow hD1 hp hk,
    nu_nonneg hD1, fun s hs => ?_⟩
  have hsum : Summable fun n => ‖nuTerm D s n‖ := by
    have h := (lseriesSummable_nu hD1 hs)
    have h' : Summable (nuTerm D s) := by
      have he : (nuTerm D s : ℕ → ℂ) = LSeries.term (fun n => (nu D n : ℂ)) s :=
        funext fun n => (term_eq_nuTerm D s n).symm
      rw [he]
      exact h
    exact summable_norm_iff.2 h'
  rw [LSeries]
  simp only [term_eq_nuTerm]
  rw [← (isMultiplicative_nuTerm hD1 s).eulerProduct_tprod hsum]
  refine tprod_congr fun p => ?_
  have hp := p.prop
  have hx : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have hc : ‖(kroneckerSym D p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast abs_kroneckerSym_le_one D hD1 hp.ne_zero
  have hcx : ‖(kroneckerSym D p : ℂ) * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hx
  refine (HasSum.tsum_eq ?_)
  have h := hasSum_local_factor hcx (fun k => (nu D (p ^ k) : ℂ))
    (by simp [(isMultiplicative_nu hD1).map_one])
    (fun k hk => by rw [nu_prime_pow hD1 hp hk]; push_cast; ring)
  refine h.congr_fun fun k => ?_
  rw [nuTerm_apply (pow_ne_zero _ hp.ne_zero), natCast_pow_cpow]

end MetaMathlibExt
