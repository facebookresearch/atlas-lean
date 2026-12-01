/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients
public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# Local Euler factors at inert and ramified primes

Let `-d` be a fundamental discriminant, `K = ℚ(√-d)` and `G(s) = ∑ g_n n^{-s}` the Euler product of
Oesterlé's factors `G_p(s)` under conditions (C1) and (C2). Then for `Re s > 1/2`:
* `G_p(s) = 1` at a prime `p` inert in `K`;
* `G_p(s) = (1 + a p^{-s})(1 + b p^{-s})`, with each of `a`, `b` one of `α_p`, `β_p` or `0`, at a
  prime `p` ramified in `K`.

Condition (C1) is used in the form `|g_n n^{-1/2}| ≤ ∑_{kl = n} b_k b_l`, for a sequence `b` whose
values at the powers of `p` are those of `ν_D = |μ| ⋆ χ_D`, the Dirichlet coefficients of
`ζ_K(s)/ζ(2s)` (`MetaMathlibExt.AbsMoebiusKronecker.nu`). Then the coefficients of `G` at `p^k`
vanish for `k ≥ 1` (inert `p`) and `k ≥ 3` (ramified `p`). They are the coefficients of `G_p`
(`MetaMathlibExt.OesterleFundamentalIdentity.lSeries_coeff_prime_pow_eq`), which determine its
shape (`MetaMathlibExt.OesterleFundamentalIdentity.eulerFactor_eq_of_eulerFactorCoeff_eq_zero`).

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.eulerFactor_shape_of_kroneckerSym`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open AbsMoebiusKronecker
open scoped LSeries.notation

-- The Dirichlet convolution square at a prime power.
private lemma convolution_self_prime_pow (F : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F ⍟ F) (p ^ k) = ∑ i ∈ Finset.range (k + 1), F (p ^ i) * F (p ^ (k - i)) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b => F a * F b), Nat.divisors_prime_pow hp,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.Embedding.coeFn_mk, Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

/-- **Local Euler factors at inert and ramified primes.** Let `D` be a fundamental discriminant
and `χ_D(n) = (D/n)` the Kronecker symbol. Let `G(s) = ∑ g_n n^{-s}` converge absolutely for
`Re s > 3/2` and equal there the Euler product of Oesterlé's factors
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` (`eulerFactor`).
Assume `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` (Oesterlé's condition (C2)) and
`|g_n n^{-1/2}| ≤ ∑_{kl = n} b_k b_l` (Oesterlé's condition (C1)). Let `p` be a prime at whose
powers `b` agrees with `ν_D = |μ| ⋆ χ_D`, the Dirichlet coefficients of `ζ_K(s)/ζ(2s)` for
`K = ℚ(√D)` (`AbsMoebiusKronecker.nu`). Then for `Re s > 1/2`:
* if `p` is inert in `K` (`χ_D(p) = -1`), then `G_p(s) = 1`;
* if `p` is ramified in `K` (`χ_D(p) = 0`), then there are `a` and `b`, each one of `α_p`, `β_p` or
  `0` (so `|a|, |b| ≤ √p`), with `G_p(s) = (1 + a p^{-s})(1 + b p^{-s})` for every `s` with
  `Re s > 1/2`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1) and (C2) (p. 314), as used in
§3.5 (pp. 318–319). -/
theorem eulerFactor_shape_of_kroneckerSym {D : ℤ} (hD : IsFundamentalDiscriminant D)
    {g α β α' β' : ℕ → ℂ} {b : ℕ → ℝ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (hC1 : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ (b ⍟ b) n)
    {p : ℕ} (hp : p.Prime) (hb : ∀ i, b (p ^ i) = (nu D (p ^ i) : ℝ)) :
    (kroneckerSym D p = -1 → ∀ s : ℂ, 1 / 2 < s.re → eulerFactor α β α' β' p s = 1) ∧
      (kroneckerSym D p = 0 → ∃ u v : ℂ, (u = α p ∨ u = β p ∨ u = 0) ∧
        (v = α p ∨ v = β p ∨ v = 0) ∧ ∀ s : ℂ, 1 / 2 < s.re →
          eulerFactor α β α' β' p s = eulerFactor (fun _ => u) (fun _ => v) 0 0 p s) := by
  have hD1 := hD.ne_neg_one
  have hshape := eulerFactor_eq_of_eulerFactorCoeff_eq_zero (α := α) (β := β) hp
    (hC2 p hp).2.2.1 (hC2 p hp).2.2.2
  -- the coefficient of `G_p` at `X^k` vanishes when `(b ⋆ b)(p^k) = 0`
  have hvan : ∀ k, (b ⍟ b) (p ^ k) = 0 →
      eulerFactorCoeff (α p) (β p) (α' p) (β' p) k = 0 := by
    intro k hk
    rw [← lSeries_coeff_prime_pow_eq hg hprod hC2 hp k]
    have h := hC1 (p ^ k) (pow_ne_zero _ hp.ne_zero)
    rw [hk, norm_mul, Complex.norm_natCast_cpow_of_pos (pow_pos hp.pos k)] at h
    have hpos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℂ)).re :=
      Real.rpow_pos_of_pos (by exact_mod_cast pow_pos hp.pos k) _
    have h0 : ‖g (p ^ k)‖ ≤ 0 := by nlinarith [norm_nonneg (g (p ^ k))]
    exact norm_le_zero_iff.mp h0
  -- `(b ⋆ b)(p^k) = 0` when `b` vanishes at `p^i` for `i ≥ m` and `k ≥ 2m - 1`
  have hconv : ∀ m k, (∀ i, m ≤ i → b (p ^ i) = 0) → 2 * m ≤ k + 1 → (b ⍟ b) (p ^ k) = 0 := by
    intro m k hm hk
    rw [convolution_self_prime_pow b hp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rcases le_or_gt m i with h | h
    · rw [hm i h, zero_mul]
    · rw [hm (k - i) (by omega), mul_zero]
  refine ⟨fun hχ => hshape.1 fun k hk => hvan k (hconv 1 k (fun i hi => ?_) (by omega)),
    fun hχ => hshape.2 fun k hk => hvan k (hconv 2 k (fun i hi => ?_) (by omega))⟩
  · rw [hb, nu_prime_pow hD1 hp hi, hχ]
    simp
  · rw [hb, nu_prime_pow hD1 hp (by omega), hχ, zero_pow (by omega)]
    simp

end OesterleFundamentalIdentity
end MetaMathlibExt
