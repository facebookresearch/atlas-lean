/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# Domination of the Euler factors at split primes by `|μ| ⋆ χ_D`

Let `D` be a fundamental discriminant, `χ_D(n) = (D/n)`, and `ν_D = |μ| ⋆ χ_D`
(`MetaMathlibExt.absMoebius_mul_kroneckerSym_values_hasProd`). For a finite set `S` of primes
with `χ_D(p) = 1`, the product `∏_{p ∈ S} (1 + p^{-s})/(1 - p^{-s})` is the L-series of the
function `g_S` equal to `2^{ω(n)}` on the `n ≥ 1` whose prime factors all lie in `S` and `0`
elsewhere, and `0 ≤ g_S(n) ≤ ν_D(n)` for every `n`: in Oesterlé's notation
`∏_{p ∈ S} (1 + p^{-s})/(1 - p^{-s}) ≪ ∑ ν_D(n) n^{-s}`. For `D ≠ 1` and `K = ℚ(√D)` the right side
is `ζ_K(s)/ζ(2s)`, which this file does not prove.

## Proof

On the `n` with prime factors in `S`, `ν_D(n) = ∏_{p | n} ν_D(p^{v_p(n)}) = 2^{ω(n)}`, as
`ν_D(p^k) = 2` for split `p` and `k ≥ 1`. The function `g_S` is multiplicative and bounded by
`|μ| ⋆ 1`, so its L-series converges absolutely for `Re s > 1`; Mathlib's Euler product
`ArithmeticFunction.IsMultiplicative.eulerProduct_tprod` has local factor `(1 + x)/(1 - x)` at
`p ∈ S` and `1` elsewhere.

## Source

J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, the notation `A ≪ B` (§3, p. 314) and the proof of
Lemme 1 of §3.5 (p. 318), "(cf. 1.4)".
-/

@[expose] public section

namespace MetaMathlibExt

open ArithmeticFunction Complex AbsMoebiusKronecker

namespace SplitPrimeEulerFactors

-- The coefficients `g_S` of `∏_{p ∈ S} (1 + p^{-s})/(1 - p^{-s})`: `2^{ω(n)}` when `n ≥ 1` has all
-- its prime factors in `S`, and `0` otherwise; it appears in the statement of
-- `MetaMathlibExt.splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym`.
noncomputable def splitCoeff (S : Finset ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ n.primeFactors ⊆ S then 2 ^ n.primeFactors.card else 0, by simp⟩

private theorem splitCoeff_apply (S : Finset ℕ) (n : ℕ) :
    splitCoeff S n = if n ≠ 0 ∧ n.primeFactors ⊆ S then 2 ^ n.primeFactors.card else 0 := rfl

private theorem splitCoeff_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ splitCoeff S n := by
  rw [splitCoeff_apply]; split_ifs <;> positivity

private theorem isMultiplicative_splitCoeff (S : Finset ℕ) : (splitCoeff S).IsMultiplicative := by
  refine ⟨by simp [splitCoeff_apply], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · subst hm
    have : n = 1 := by simpa using h
    simp [splitCoeff_apply, this]
  by_cases hn : n = 0
  · subst hn
    have : m = 1 := by simpa using h
    simp [splitCoeff_apply, this]
  simp only [splitCoeff_apply, mul_ne_zero hm hn, hm, hn, ne_eq, not_false_eq_true, true_and,
    h.primeFactors_mul, Finset.union_subset_iff]
  by_cases hmS : m.primeFactors ⊆ S <;> by_cases hnS : n.primeFactors ⊆ S <;>
    simp [hmS, hnS, Finset.card_union_of_disjoint h.disjoint_primeFactors, pow_add]

private theorem splitCoeff_prime_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    splitCoeff S (p ^ k) = if p ∈ S then 2 else 0 := by
  rw [splitCoeff_apply, Nat.primeFactors_prime_pow (by omega) hp]
  simp [hp.ne_zero]

-- `ν_D(p^k) = 2` for a split prime `p` and `k ≥ 1`.
private theorem nu_split_prime_pow {D : ℤ} (hD : IsFundamentalDiscriminant D) {p : ℕ}
    (hp : p.Prime) (hχ : kroneckerSym D p = 1) {k : ℕ} (hk : 1 ≤ k) : nu D (p ^ k) = 2 := by
  rw [nu_prime_pow hD.ne_neg_one hp hk, hχ]
  norm_num

-- `g_S ≤ ν_D` when every prime of `S` splits.
private theorem splitCoeff_le_nu {D : ℤ} (hD : IsFundamentalDiscriminant D) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ kroneckerSym D p = 1) (n : ℕ) : splitCoeff S n ≤ nu D n := by
  have hmult := isMultiplicative_nu hD.ne_neg_one
  rw [splitCoeff_apply]
  split_ifs with h
  · obtain ⟨hn, hsub⟩ := h
    rw [hmult.multiplicative_factorization (nu D) hn, Finsupp.prod, Nat.support_factorization]
    rw [Finset.prod_congr rfl fun p hp => nu_split_prime_pow hD (hS p (hsub hp)).1
      (hS p (hsub hp)).2 (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
        hn (Nat.dvd_of_mem_primeFactors hp))]
    simp
  · exact nu_nonneg hD.ne_neg_one n

-- `|μ| ⋆ 1`, a bound for `g_S`.
private noncomputable def absMoebiusZeta : ArithmeticFunction ℤ :=
  absMoebius * (zeta : ArithmeticFunction ℤ)

private theorem isMultiplicative_absMoebiusZeta : absMoebiusZeta.IsMultiplicative := by
  refine IsMultiplicative.mul ⟨by simp [absMoebius], fun {m n} h => ?_⟩
    isMultiplicative_zeta.natCast
  change |moebius (m * n)| = |moebius m| * |moebius n|
  rw [isMultiplicative_moebius.map_mul_of_coprime h, abs_mul]

private theorem absMoebiusZeta_prime_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    absMoebiusZeta (p ^ k) = 2 := by
  rw [absMoebiusZeta, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  have hterm : ∀ i ∈ Finset.range (k + 1), absMoebius (p ^ i) = if i ≤ 1 then 1 else 0 := by
    intro i _
    change |moebius (p ^ i)| = _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    rw [moebius_apply_prime_pow hp hi.ne']
    rcases Nat.lt_or_ge i 2 with h | h
    · have : i = 1 := by omega
      simp [this]
    · simp [show i ≠ 1 by omega, show ¬ i ≤ 1 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (k + 1)).filter (fun i => i ≤ 1) = {0, 1} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]; omega
  rw [hfilt, Finset.sum_pair (by norm_num)]
  norm_num

private theorem splitCoeff_le_absMoebiusZeta (S : Finset ℕ) (n : ℕ) :
    splitCoeff S n ≤ absMoebiusZeta n := by
  rw [splitCoeff_apply]
  split_ifs with h
  · rw [isMultiplicative_absMoebiusZeta.multiplicative_factorization _ h.1, Finsupp.prod,
      Nat.support_factorization, Finset.prod_congr rfl fun p hp => absMoebiusZeta_prime_pow
        (Nat.prime_of_mem_primeFactors hp) (Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp) h.1 (Nat.dvd_of_mem_primeFactors hp))]
    simp
  · rw [absMoebiusZeta, coe_mul_zeta_apply]
    exact Finset.sum_nonneg fun d _ => abs_nonneg _

private theorem lseriesSummable_absMoebiusZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (absMoebiusZeta n : ℂ)) s := by
  have h := ArithmeticFunction.LSeriesSummable_mul
    (f := (absMoebius : ArithmeticFunction ℂ))
    (g := ((zeta : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => by
      change ‖((|moebius n| : ℤ) : ℂ)‖ ≤ 1
      rw [Complex.norm_intCast, ← Int.cast_abs, abs_abs]
      exact_mod_cast abs_moebius_le_one) hs)
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => by
      simp [zeta_apply, hn]) hs)
  rw [← intCoe_mul] at h
  simpa [absMoebiusZeta] using h

-- `n ↦ g_S(n) n^{-s}` as a complex arithmetic function.
private noncomputable def splitTerm (S : Finset ℕ) (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (splitCoeff S n : ℂ) * (n : ℂ) ^ (-s), by simp⟩

private theorem splitTerm_apply {S : Finset ℕ} {s : ℂ} {n : ℕ} (hn : n ≠ 0) :
    splitTerm S s n = (splitCoeff S n : ℂ) * (n : ℂ) ^ (-s) := by
  simp [splitTerm, hn]

private theorem isMultiplicative_splitTerm (S : Finset ℕ) (s : ℂ) :
    (splitTerm S s).IsMultiplicative := by
  refine ⟨by simp [splitTerm, (isMultiplicative_splitCoeff S).map_one], fun {m n} h => ?_⟩
  by_cases hm : m = 0
  · simp [splitTerm, hm]
  by_cases hn : n = 0
  · simp [splitTerm, hn]
  rw [splitTerm_apply (mul_ne_zero hm hn), splitTerm_apply hm, splitTerm_apply hn,
    (isMultiplicative_splitCoeff S).map_mul_of_coprime h, Nat.cast_mul,
    natCast_mul_natCast_cpow, Int.cast_mul]
  ring

private theorem term_eq_splitTerm (S : Finset ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (splitCoeff S n : ℂ)) s n = splitTerm S s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [splitTerm]
  rw [LSeries.term_of_ne_zero hn, splitTerm_apply hn, cpow_neg, div_eq_mul_inv]

end SplitPrimeEulerFactors

open SplitPrimeEulerFactors

/-- **Domination of the Euler factors at split primes by `|μ| ⋆ χ_D`.** Let `D` be a
fundamental discriminant, let `χ_D(n) = (D/n)` be the Kronecker symbol, let `ν_D = |μ| ⋆ χ_D` be
the Dirichlet convolution of the absolute value of the Möbius function with `χ_D`, and let `S` be a
finite set of primes `p` with `χ_D(p) = 1`.
Write `g_S(n)` for the coefficients of
$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} = \sum_{n \ge 1} g_S(n)\, n^{-s}
  \qquad (\operatorname{Re} s > 1),$$
namely `g_S(n) = 2^{ω(n)}` when all prime factors of `n ≥ 1` lie in `S` and `g_S(n) = 0`
otherwise. Then `|g_S(n)| ≤ ν_D(n)` for every `n ≥ 1`: in the notation `A ≪ B` for `|a_n| ≤ b_n`,
$$\prod_{p \in S} \frac{1 + p^{-s}}{1 - p^{-s}} \ll \sum_{n \ge 1} \nu_D(n)\, n^{-s}.$$

Here `ν_D` is `MetaMathlibExt.AbsMoebiusKronecker.nu D`, whose L-series is the Euler product
`∏_p (1 + p^{-s})/(1 - χ_D(p) p^{-s})` by
`MetaMathlibExt.absMoebius_mul_kroneckerSym_values_hasProd`;
`g_S` is `MetaMathlibExt.SplitPrimeEulerFactors.splitCoeff S`, and `χ_D` is the Kronecker symbol
`MetaMathlibExt.kroneckerSym D`. For `D ≠ 1` and `K = ℚ(√D)`, the factorization
`ζ_K = ζ · L(s, χ_D)` makes the right side `ζ_K(s)/ζ(2s)` (Oesterlé's (1.3.2), stated there for
imaginary `K`); that identification is not part of this statement.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, the notation `A ≪ B` (§3, p. 314) and, for two
split primes, the proof of Lemme 1 of §3.5 (p. 318), "(cf. 1.4)". -/
theorem splitPrime_eulerFactors_le_absMoebius_mul_kroneckerSym {D : ℤ}
    (hD : IsFundamentalDiscriminant D) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ kroneckerSym D p = 1) :
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (splitCoeff S n : ℂ)) s =
        ∏ p ∈ S, (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s))) ∧
      ∀ n : ℕ, |splitCoeff S n| ≤ nu D n := by
  refine ⟨fun s hs => ?_, fun n => by
    rw [abs_of_nonneg (splitCoeff_nonneg S n)]; exact splitCoeff_le_nu hD hS n⟩
  have hsum : Summable fun n => ‖splitTerm S s n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (lseriesSummable_absMoebiusZeta hs).norm
    rw [← term_eq_splitTerm]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := splitCoeff_nonneg S n
    have h2 := splitCoeff_le_absMoebiusZeta S n
    rw [Complex.norm_intCast, Complex.norm_intCast,
      abs_of_nonneg (by exact_mod_cast h1 : (0 : ℝ) ≤ (splitCoeff S n : ℝ)),
      abs_of_nonneg (by exact_mod_cast h1.trans h2 : (0 : ℝ) ≤ (absMoebiusZeta n : ℝ))]
    exact_mod_cast h2
  rw [LSeries]
  simp only [term_eq_splitTerm]
  rw [← (isMultiplicative_splitTerm S s).eulerProduct_tprod hsum]
  -- The local factors.
  have hloc : ∀ p : Nat.Primes, ∑' e : ℕ, splitTerm S s ((p : ℕ) ^ e) =
      if (p : ℕ) ∈ S then (1 + ((p : ℕ) : ℂ) ^ (-s)) / (1 - ((p : ℕ) : ℂ) ^ (-s)) else 1 := by
    intro p
    have hp := p.prop
    have hx : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have hterm : ∀ e : ℕ, splitTerm S s ((p : ℕ) ^ e) =
        (if e = 0 then 1 else if (p : ℕ) ∈ S then 2 else 0) * (((p : ℕ) : ℂ) ^ (-s)) ^ e := by
      intro e
      rw [splitTerm_apply (pow_ne_zero _ hp.ne_zero), Nat.cast_pow,
        ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
      rcases Nat.eq_zero_or_pos e with rfl | he
      · simp [(isMultiplicative_splitCoeff S).map_one]
      simp only [splitCoeff_prime_pow hp he, he.ne', ↓reduceIte]
      split_ifs <;> simp
    simp only [hterm]
    set x := ((p : ℕ) : ℂ) ^ (-s)
    have hne : 1 - x ≠ 0 := fun h => by
      have : x = 1 := by linear_combination -h
      rw [this, norm_one] at hx; exact lt_irrefl _ hx
    split_ifs with hpS
    · refine HasSum.tsum_eq ((hasSum_nat_add_iff' 1).1 ?_)
      rw [Finset.sum_range_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_zero, mul_one]
      have hg := (hasSum_geometric_of_norm_lt_one hx).mul_left (2 * x)
      convert hg using 1
      · funext e; rw [pow_succ]; ring
      · rw [div_eq_mul_inv]
        linear_combination (mul_inv_cancel₀ hne)
    · rw [tsum_eq_single 0 fun e he => by simp [he]]
      simp
  rw [tprod_congr hloc]
  set T : Finset Nat.Primes := S.preimage (fun p : Nat.Primes => (p : ℕ))
    Subtype.coe_injective.injOn
  rw [tprod_eq_prod (s := T) fun p hp => ite_eq_right_iff.2 fun h =>
    absurd (Finset.mem_preimage.2 h) hp]
  refine (Finset.prod_congr rfl fun b hb => ?_).trans
    (Finset.prod_preimage (fun p : Nat.Primes => (p : ℕ)) S Subtype.coe_injective.injOn
      (fun p : ℕ => (1 + (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (-s)))
      fun p hp hpr => absurd ⟨⟨p, (hS p hp).1⟩, rfl⟩ hpr)
  exact ite_eq_left_iff.2 fun h => absurd (Finset.mem_preimage.1 hb) h

end MetaMathlibExt
