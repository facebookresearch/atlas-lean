/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.LSeries.LiouvilleTwistLocalFactor
public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesExpansion

/-!
# Oesterlé's condition (C1) for `L(f, s) L(f ⊗ λ, s)`, coefficientwise

Let `a` be the coefficients of a normalized weight-two Hecke eigenform of level `N` (`a 1 = 1`,
multiplicative, with the Hecke recursions at the primes `p ∤ N` and `p ∣ N`), real at the primes,
with `|a_p| ≤ 2√p` for `p ∤ N` and `|a_p| ≤ 1` for `p ∣ N`. Then the coefficients `ψ = a ⍟ λa`
of `L(a, s) L(λa, s)`, `λ(n) = (-1)^{Ω(n)}`, satisfy `|ψ_n| ≤ √n z_n`, where `z_n` are the
coefficients of `ζ(2s)²`
(`MetaMathlibExt.norm_convolution_liouville_le_sqrt_mul_zetaTwoSqCoeffs`).

## Proof

`ψ` is multiplicative. At a prime `p` the power series `∑_k ψ(p^k) X^k` is the inverse of
`(1 - a_p X + p X²)(1 + a_p X + p X²) = (1 - α² X²)(1 - β² X²)`, with `α + β = a_p`, `αβ = p`,
`|α| = |β| = √p` (as `a_p` is real and `|a_p| ≤ 2√p`), and of `1 - a_p² X²` when `p ∣ N`. So
`ψ(p^k) = 0` for odd `k` and `|ψ(p^{2m})| ≤ (m + 1) p^m = √(p^{2m}) z(p^{2m})`
(`MetaMathlibExt.liouvilleTwistLocalFactor_coeff`); multiplicativity gives `|ψ(n)| ≤ √n z(n)`.

## Main results

* `MetaMathlibExt.norm_convolution_liouville_le_sqrt_mul_zetaTwoSqCoeffs`.
-/

@[expose] public section

open ArithmeticFunction
open scoped LSeries.notation

namespace MetaMathlibExt

namespace OesterleProp2PsiCoefficients

-- `z(m²) ≥ d(m)` for the coefficients `z` of `ζ(2s)²`.
private theorem card_divisors_le_zetaTwoSqCoeffs {m : ℕ} (hm : m ≠ 0) :
    (m.divisors.card : ℝ) ≤ MetaMathlibExt.zetaTwoSqCoeffs (m ^ 2) := by
  rw [MetaMathlibExt.zetaTwoSqCoeffs, LSeries.convolution_def]
  simp only
  set S := m.divisors.image (fun i => (i ^ 2, (m / i) ^ 2)) with hS
  have hinj : Set.InjOn (fun i => (i ^ 2, (m / i) ^ 2)) m.divisors := by
    intro i _ j _ h
    have := congrArg Prod.fst h
    simpa using (Nat.pow_left_injective two_ne_zero) this
  have hsub : S ⊆ (m ^ 2).divisorsAntidiagonal := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Nat.mem_divisorsAntidiagonal]
    refine ⟨?_, pow_ne_zero _ hm⟩
    rw [← mul_pow, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)]
  calc (m.divisors.card : ℝ) = ∑ x ∈ S, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS, Finset.card_image_of_injOn hinj]
    _ = ∑ x ∈ S, ((if IsSquare x.1 then 1 else 0) * (if IsSquare x.2 then 1 else 0) : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hS, Finset.mem_image] at hx
        obtain ⟨i, _, rfl⟩ := hx
        simp only [show IsSquare (i ^ 2) from ⟨i, sq i⟩,
          show IsSquare ((m / i) ^ 2) from ⟨m / i, sq _⟩, ite_true, mul_one]
    _ ≤ ∑ x ∈ (m ^ 2).divisorsAntidiagonal,
          ((if IsSquare x.1 then 1 else 0) * (if IsSquare x.2 then 1 else 0) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_
        positivity

-- A multiplicative function vanishing at odd prime powers and with `|G(p^{2m})| ≤ (m+1) p^m` is
-- bounded by `√n z(n)`.
private theorem norm_le_sqrt_mul_zetaTwoSqCoeffs (G : ArithmeticFunction ℂ)
    (hG : G.IsMultiplicative)
    (hodd : ∀ p, p.Prime → ∀ m : ℕ, G (p ^ (2 * m + 1)) = 0)
    (heven : ∀ p, p.Prime → ∀ m : ℕ, ‖G (p ^ (2 * m))‖ ≤ ((m : ℝ) + 1) * (p : ℝ) ^ m) {n : ℕ}
    (hn : n ≠ 0) : ‖G n‖ ≤ √(n : ℝ) * MetaMathlibExt.zetaTwoSqCoeffs n := by
  have hfac : ∀ k : ℕ, k ≠ 0 → G k = ∏ p ∈ k.primeFactors, G (p ^ k.factorization p) :=
    fun k hk => by
      rw [hG.multiplicative_factorization G hk, Nat.prod_factorization_eq_prod_primeFactors]
  by_cases hsq : IsSquare n
  · obtain ⟨m, rfl⟩ := hsq
    have hm : m ≠ 0 := by rintro rfl; exact hn (by simp)
    have hpf : (m * m).primeFactors = m.primeFactors := by
      rw [Nat.primeFactors_mul hm hm, Finset.union_self]
    have hfm : ∀ p, (m * m).factorization p = 2 * m.factorization p := fun p => by
      rw [Nat.factorization_mul hm hm, Finsupp.add_apply]; ring
    have hGm : ‖G (m * m)‖ ≤ (m.divisors.card : ℝ) * m := by
      rw [hfac _ (mul_ne_zero hm hm), hpf, norm_prod]
      calc ∏ p ∈ m.primeFactors, ‖G (p ^ (m * m).factorization p)‖
          ≤ ∏ p ∈ m.primeFactors,
              (((m.factorization p : ℕ) : ℝ) + 1) * (p : ℝ) ^ m.factorization p :=
            Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => by
              rw [hfm]; exact heven p (Nat.prime_of_mem_primeFactors hp) _
        _ = (m.divisors.card : ℝ) * m := by
            rw [Finset.prod_mul_distrib, Nat.card_divisors hm]
            congr 1
            · push_cast; rfl
            · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
              rw [Nat.prod_factorization_eq_prod_primeFactors]
              push_cast; rfl
    have hz := card_divisors_le_zetaTwoSqCoeffs hm
    rw [sq] at hz
    have hsqrt : √((m * m : ℕ) : ℝ) = m := by
      push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg m)
    rw [hsqrt]
    calc ‖G (m * m)‖ ≤ (m.divisors.card : ℝ) * m := hGm
      _ ≤ MetaMathlibExt.zetaTwoSqCoeffs (m * m) * m :=
          mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg m)
      _ = (m : ℝ) * MetaMathlibExt.zetaTwoSqCoeffs (m * m) := mul_comm _ _
  · have hex : ∃ p, ¬ Even (n.factorization p) := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hsq (Nat.isSquare_iff_even_factorization.mpr fun p _ => h p)
    obtain ⟨p, hp⟩ := hex
    have hp0 : n.factorization p ≠ 0 := fun h => hp (by rw [h]; exact ⟨0, rfl⟩)
    have hpm : p ∈ n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 hp0
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hp
    have hzero : G n = 0 := by
      rw [hfac n hn]
      refine Finset.prod_eq_zero hpm ?_
      rw [hm]; exact hodd p (Nat.prime_of_mem_primeFactors hpm) m
    rw [hzero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (by
      rw [MetaMathlibExt.zetaTwoSqCoeffs, LSeries.convolution_def]
      exact Finset.sum_nonneg fun x _ => by positivity)

-- The arithmetic function `n ↦ f n` for `n ≠ 0`.
private noncomputable def toAF (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

private theorem toAF_apply (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) : toAF f n = f n := by
  change (if n = 0 then 0 else f n) = f n
  simp [hn]

private theorem toAF_mul_apply (f g : ℕ → ℂ) (n : ℕ) : (toAF f * toAF g) n = (f ⍟ g) n := by
  rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.1 hx
  have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hx'.1 ▸ hx'.2)
  have h2 : x.2 ≠ 0 := right_ne_zero_of_mul (hx'.1 ▸ hx'.2)
  rw [toAF_apply f h1, toAF_apply g h2]

private theorem isMultiplicative_toAF (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n) : (toAF f).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [toAF_apply f one_ne_zero, h1], fun {m n} hm hn hmn => ?_⟩
  rw [toAF_apply f (mul_ne_zero hm hn), toAF_apply f hm, toAF_apply f hn, hmul m n hmn]

end OesterleProp2PsiCoefficients

open OesterleProp2PsiCoefficients in
/-- **Oesterlé's condition (C1) for `L(f, s) L(f ⊗ λ, s)`, coefficientwise.** Let `N ≥ 1` and let
`a : ℕ → ℂ` satisfy `a 1 = 1`, `a (mn) = a m a n` for coprime `m`, `n`, the recursions
`a(p^{k+2}) = a_p a(p^{k+1}) - p a(p^k)` for primes `p ∤ N` and `a(p^{k+2}) = a_p a(p^{k+1})` for
primes `p ∣ N`, with `a_p` real, `|a_p| ≤ 2√p` for `p ∤ N` and `|a_p| ≤ 1` for `p ∣ N`. Then
`ψ = a ⍟ λa`, `λ(n) = (-1)^{Ω(n)}`, satisfies `|ψ_n| ≤ √n z_n` for every `n ≥ 1`, where `z_n` are
the coefficients of `ζ(2s)²` (`zetaTwoSqCoeffs`).

For a normalized weight-two newform `f` with `a = (qExpansion 1 f).coeff`, `ψ` are the coefficients
of `L(f, s) L(f ⊗ λ, s)`, and the bound is the first half of Oesterlé's condition (C1); this
declaration proves only the coefficient bound.

Source (cited, not read): J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1,
Proposition 2. -/
theorem norm_convolution_liouville_le_sqrt_mul_zetaTwoSqCoeffs {N : ℕ} {a : ℕ → ℂ}
    (ha1 : a 1 = 1) (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hgood : ∀ p k : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k))
    (hbad : ∀ p k : ℕ, p.Prime → p ∣ N → a (p ^ (k + 2)) = a p * a (p ^ (k + 1)))
    (hreal : ∀ p : ℕ, p.Prime → (starRingEnd ℂ) (a p) = a p)
    (hRP : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ‖a p‖ ≤ 2 * √(p : ℝ))
    (hbadle : ∀ p : ℕ, p.Prime → p ∣ N → ‖a p‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    ‖(a ⍟ fun n => (-1) ^ cardFactors n * a n) n‖ ≤
      √(n : ℝ) * MetaMathlibExt.zetaTwoSqCoeffs n := by
  set b : ℕ → ℂ := fun n => (-1) ^ cardFactors n * a n with hb
  have hAm : (toAF a).IsMultiplicative := isMultiplicative_toAF a ha1 hmul
  have hBm : (toAF b).IsMultiplicative := isMultiplicative_toAF b (by simp [hb, ha1])
    (fun m n hmn => by
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Nat.coprime_zero_left] at hmn
        subst hmn
        simp [hb, ha1]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [Nat.coprime_zero_right] at hmn
        subst hmn
        simp [hb, ha1]
      simp only [hb, cardFactors_mul hm hn, pow_add, hmul m n hmn]
      ring)
  have hG : (toAF a * toAF b).IsMultiplicative := hAm.mul hBm
  have hloc : ∀ p : ℕ, p.Prime → ∀ k : ℕ, (toAF a * toAF b) (p ^ k) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, a (p ^ x.1) * ((-1) ^ x.2 * a (p ^ x.2)) := by
    intro p hp k
    have h := congrArg (PowerSeries.coeff k) (powerSeries_mk_convolution_prime_pow a b hp)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at h
    rw [toAF_mul_apply, h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [PowerSeries.coeff_mk, hb, cardFactors_apply_prime_pow hp]
  have hlocal : ∀ p : ℕ, p.Prime → (∀ m : ℕ, (toAF a * toAF b) (p ^ (2 * m + 1)) = 0) ∧
      ∀ m : ℕ, ‖(toAF a * toAF b) (p ^ (2 * m))‖ ≤ ((m : ℝ) + 1) * (p : ℝ) ^ m := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    set u : ℕ → ℂ := fun i => a (p ^ i) with hu
    have hu0 : u 0 = 1 := by simp [hu, ha1]
    have hu1 : u 1 = a p := by simp [hu]
    set r : ℝ := (a p).re with hr
    have har : a p = (r : ℂ) := by
      apply Complex.ext
      · simp [hr]
      · have := congrArg Complex.im (hreal p hp)
        simp only [Complex.conj_im] at this
        simp; linarith
    by_cases hpN : p ∣ N
    · have hrec : ∀ k, u (k + 2) = a p * u (k + 1) - 0 * u k := fun k => by
        simp [hu, hbad p k hp hpN]
      have hA : ‖a p ^ 2‖ ≤ (p : ℝ) := by
        rw [norm_pow]
        have := hbadle p hp hpN
        nlinarith [norm_nonneg (a p)]
      obtain ⟨hodd, heven⟩ := liouvilleTwistLocalFactor_coeff u (a p) 0 (a p ^ 2) 0 p hu0 hu1
        hrec (by ring) (by ring) hA (by simp)
      exact ⟨fun m => by rw [hloc p hp]; exact hodd m, fun m => by rw [hloc p hp]; exact heven m⟩
    · have hrec : ∀ k, u (k + 2) = a p * u (k + 1) - (p : ℂ) * u k := fun k => by
        simp [hu, hgood p k hp hpN]
      have hr2 : r ^ 2 ≤ 4 * p := by
        have h := hRP p hp hpN
        rw [har, Complex.norm_real, Real.norm_eq_abs] at h
        have h4 : (2 * √(p : ℝ)) ^ 2 = 4 * p := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        nlinarith [abs_nonneg r, sq_abs r]
      set s : ℝ := √(4 * p - r ^ 2) with hs
      have hs2 : s ^ 2 = 4 * p - r ^ 2 := Real.sq_sqrt (by linarith)
      set α : ℂ := ((r : ℂ) + s * Complex.I) / 2 with hα
      set β : ℂ := ((r : ℂ) - s * Complex.I) / 2 with hβ
      have hsum : α + β = a p := by rw [har, hα, hβ]; ring
      have hprod : α * β = p := by
        rw [hα, hβ]
        have : ((r : ℂ) + s * Complex.I) * ((r : ℂ) - s * Complex.I) = (r ^ 2 + s ^ 2 : ℝ) := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [div_mul_div_comm, this, hs2]; push_cast; ring
      have hnα : ‖α‖ ^ 2 = p := by
        rw [Complex.sq_norm, Complex.normSq_apply, hα]
        simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im]
        norm_num
        nlinarith [hs2]
      have hnβ : ‖β‖ ^ 2 = p := by
        rw [Complex.sq_norm, Complex.normSq_apply, hβ]
        simp only [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im]
        norm_num
        nlinarith [hs2]
      obtain ⟨hodd, heven⟩ := liouvilleTwistLocalFactor_coeff u (a p) p (α ^ 2) (β ^ 2) p hu0
        hu1 hrec (by rw [← hsum]; linear_combination (-2 : ℂ) * hprod)
        (by rw [← mul_pow, hprod]) (by rw [norm_pow, hnα]) (by rw [norm_pow, hnβ])
      exact ⟨fun m => by rw [hloc p hp]; exact hodd m, fun m => by rw [hloc p hp]; exact heven m⟩
  have h := norm_le_sqrt_mul_zetaTwoSqCoeffs (toAF a * toAF b) hG
    (fun p hp => (hlocal p hp).1) (fun p hp => (hlocal p hp).2) hn
  rwa [toAF_mul_apply] at h

end MetaMathlibExt
