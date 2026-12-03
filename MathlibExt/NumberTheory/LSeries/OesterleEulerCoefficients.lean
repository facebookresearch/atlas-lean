/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.PrimePowerValues
public import MathlibExt.NumberTheory.LSeries.OesterleEulerFactorShape
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# The Dirichlet coefficients of an Oesterlé Euler product at prime powers

Let `G(s) = ∑ g_n n^{-s}` be the Euler product `∏_p G_p(s)` of Oesterlé's factors
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` with
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` (condition (C2)) for `Re s > 3/2`. Then for every prime `p`
and `k ≥ 0`, `g_{p^k}` is the coefficient of `X^k` in
`(1 + α_p X)(1 + β_p X)(1 + α'_p X)⁻¹(1 + β'_p X)⁻¹`
(`MetaMathlibExt.OesterleFundamentalIdentity.eulerFactorCoeff`).

The proof writes the Euler product as the Dirichlet series of the convolution of four
multiplicative functions `ArithmeticFunction.ofPrimePowerValues a`, with prime-power values the
coefficients of `1 + α_p X`, `1 + β_p X`, `(1 + α'_p X)⁻¹` and `(1 + β'_p X)⁻¹`. The coefficients
are then compared by the uniqueness of Dirichlet coefficients
(`LSeries.eq_of_LSeries_eventually_eq`).

Generic facts used on the way, stated outside the Oesterlé namespace:
* `ArithmeticFunction.norm_ofPrimePowerValues_le_sqrt`,
  `ArithmeticFunction.LSeriesSummable_ofPrimePowerValues` and
  `ArithmeticFunction.LSeries_ofPrimePowerValues_eulerProduct_hasProd`: for
  `f = ofPrimePowerValues a`, the bound `|f(n)| ≤ √n` and summability for `Re s > 3/2` when
  `|a p k| ≤ √(p ^ k)` for every prime `p` and `k ≠ 0`, and the Euler product
  `∏_p ∑_k a p k p^{-ks}` of `f` for `Re s > 3/2` when moreover `a p 0 = 1` at every prime;
* `LSeries.convolution_apply_prime_pow` and `LSeries.mk_convolution_prime_pow`: the values of a
  Dirichlet convolution at the powers of a prime are the Cauchy product of the values of its
  factors.

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.lSeries_coeff_prime_pow_eq`.
-/

@[expose] public section

open PowerSeries Complex
open scoped LSeries.notation

namespace ArithmeticFunction

-- If `|a p k| ≤ √(p ^ k)` for every prime `p` and `k ≠ 0`, then the multiplicative function
-- `f = ofPrimePowerValues a` satisfies `|f(n)| ≤ √n` for every `n`.
theorem norm_ofPrimePowerValues_le_sqrt {R : Type*} [NormedField R] {a : ℕ → ℕ → R}
    (hb : ∀ p k, p.Prime → k ≠ 0 → ‖a p k‖ ≤ √((p : ℝ) ^ k)) {n : ℕ} :
    ‖ofPrimePowerValues a n‖ ≤ √(n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsq : √(n : ℝ) = n.factorization.prod fun p k => √(((p ^ k : ℕ) : ℝ)) :=
    Nat.multiplicative_factorization (fun n : ℕ => √(n : ℝ))
      (fun x y _ => by push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _) (by simp) hn
  rw [hsq, ofPrimePowerValues_apply_of_ne_zero a hn, Finsupp.prod, Finsupp.prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hk : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [Nat.support_factorization] at hp
  push_cast
  exact hb p _ (Nat.prime_of_mem_primeFactors hp) hk

-- Under the same bound, the Dirichlet series of `ofPrimePowerValues a` converges absolutely for
-- `Re s > 3/2`.
theorem LSeriesSummable_ofPrimePowerValues {a : ℕ → ℕ → ℂ}
    (hb : ∀ p k, p.Prime → k ≠ 0 → ‖a p k‖ ≤ √((p : ℝ) ^ k)) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (ofPrimePowerValues a) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2) hs ⟨1, fun n _ => ?_⟩
  rw [one_mul, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact norm_ofPrimePowerValues_le_sqrt hb

-- `(p ^ e)^s = (p^s)^e` for natural numbers.
private lemma natCast_pow_cpow (p e : ℕ) (s : ℂ) : ((p ^ e : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

-- Under the same bound, and with `a p 0 = 1` at every prime, the Dirichlet series of
-- `ofPrimePowerValues a` is the Euler product `∏_p ∑_k a p k p^{-ks}` for `Re s > 3/2`.
theorem LSeries_ofPrimePowerValues_eulerProduct_hasProd {a : ℕ → ℕ → ℂ}
    (ha : ∀ p, p.Prime → a p 0 = 1) (hb : ∀ p k, p.Prime → k ≠ 0 → ‖a p k‖ ≤ √((p : ℝ) ^ k))
    {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k, a p k * ((p : ℂ) ^ (-s)) ^ k)
      (LSeries (ofPrimePowerValues a) s) := by
  have hsum := LSeriesSummable_ofPrimePowerValues hb hs
  have hmul := isMultiplicative_ofPrimePowerValues a
  have h := EulerProduct.eulerProduct_hasProd (f := LSeries.term (ofPrimePowerValues a) s)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, hmul.map_one]; simp)
    (fun {m n} hmn => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
        LSeries.term_of_ne_zero hn, hmul.map_mul_of_coprime hmn, Nat.cast_mul,
        natCast_mul_natCast_cpow, mul_div_mul_comm])
    hsum.norm (by simp)
  rw [show LSeries (ofPrimePowerValues a) s =
    ∑' n, LSeries.term (ofPrimePowerValues a) s n from rfl]
  convert h using 2 with p
  refine tsum_congr fun k => ?_
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero)]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [ha p p.prop, hmul.map_one]
  rw [ofPrimePowerValues_prime_pow a p.prop hk, natCast_pow_cpow, cpow_neg, inv_pow,
    div_eq_mul_inv]

end ArithmeticFunction

namespace LSeries

-- The Dirichlet convolution at a prime power `p ^ k` is the sum over `i ≤ k` of
-- `f (p ^ i) g (p ^ (k - i))`.
theorem convolution_apply_prime_pow {R : Type*} [Semiring R] (f g : ℕ → R) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (f ⍟ g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.Embedding.coeFn_mk, Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

-- The values of a Dirichlet convolution at the powers of a prime form the product of the power
-- series of the values of its factors there.
theorem mk_convolution_prime_pow {R : Type*} [Semiring R] (f g : ℕ → R) {p : ℕ}
    (hp : p.Prime) :
    mk (fun k => (f ⍟ g) (p ^ k)) = mk (fun k => f (p ^ k)) * mk (fun k => g (p ^ k)) := by
  ext k
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk fun k => f (p ^ k)) * coeff j (mk fun k => g (p ^ k))),
    convolution_apply_prime_pow f g hp]
  simp [coeff_mk]

end LSeries

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

-- For `0 ≤ p`, `√(p ^ k) = √p ^ k`.
private lemma sqrt_pow_eq (p : ℝ) (hp : 0 ≤ p) (k : ℕ) : √(p ^ k) = √p ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt hp]

-- The coefficients of `1 + aX`.
private lemma coeff_one_add_C_mul_X (a : ℂ) (k : ℕ) :
    coeff k (1 + C a * X : PowerSeries ℂ) = if k = 0 then 1 else if k = 1 then a else 0 := by
  rw [map_add, coeff_one, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k <;> simp

-- The local factor of `1 + aX`: `∑ coeff_k (1 + aX) x^k = 1 + ax`.
private lemma tsum_coeff_one_add (a x : ℂ) :
    ∑' k, coeff k (1 + C a * X : PowerSeries ℂ) * x ^ k = 1 + a * x := by
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
    rw [coeff_one_add_C_mul_X]
    simp only [Finset.mem_range, not_lt] at hk
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega]]
  simp [Finset.sum_range_succ, coeff_one_add_C_mul_X]

-- The local data `k ↦ coeff_k (1 + a_q X)` of the factor `1 + a_q p^{-s}`.
noncomputable def linLocal (a : ℕ → ℂ) (q k : ℕ) : ℂ := coeff k (1 + C (a q) * X)

-- The local data `k ↦ (-a_q)^k` of the factor `(1 + a_q p^{-s})⁻¹`.
def geomLocal (a : ℕ → ℂ) (q k : ℕ) : ℂ := (-a q) ^ k

-- The Dirichlet convolution of the four multiplicative functions with local data
-- `linLocal α`, `linLocal β`, `geomLocal α'` and `geomLocal β'`. Under (C2), its Dirichlet series
-- converges absolutely for `Re s > 3/2` and is there the Euler product of Oesterlé's factors
-- `eulerFactor α β α' β'` (`hasProd_eulerFactor_convolution`).
noncomputable def eulerConvolution (α β α' β' : ℕ → ℂ) : ℕ → ℂ :=
  LSeries.convolution (LSeries.convolution (LSeries.convolution
    (ArithmeticFunction.ofPrimePowerValues (linLocal α))
    (ArithmeticFunction.ofPrimePowerValues (linLocal β)))
    (ArithmeticFunction.ofPrimePowerValues (geomLocal α')))
    (ArithmeticFunction.ofPrimePowerValues (geomLocal β'))

private lemma linLocal_zero (a : ℕ → ℂ) (q : ℕ) : linLocal a q 0 = 1 := by
  simp [linLocal, coeff_one_add_C_mul_X]

private lemma geomLocal_zero (a : ℕ → ℂ) (q : ℕ) : geomLocal a q 0 = 1 := by
  simp [geomLocal]

private lemma norm_linLocal_le {a : ℕ → ℂ} (ha : ∀ q, q.Prime → ‖a q‖ ≤ √q) (q k : ℕ)
    (hq : q.Prime) : ‖linLocal a q k‖ ≤ √((q : ℝ) ^ k) := by
  have h1 : (1 : ℝ) ≤ √((q : ℝ) ^ k) :=
    Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast hq.one_lt.le))
  simp only [linLocal, coeff_one_add_C_mul_X]
  rcases k with _ | _ | k
  · simp
  · simpa using ha q hq
  · simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte, norm_zero]
    linarith

private lemma norm_geomLocal_le {a : ℕ → ℂ} (ha : ∀ q, q.Prime → ‖a q‖ ≤ √q) (q k : ℕ)
    (hq : q.Prime) : ‖geomLocal a q k‖ ≤ √((q : ℝ) ^ k) := by
  rw [geomLocal, sqrt_pow_eq _ (Nat.cast_nonneg q), norm_pow, norm_neg]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha q hq) k

-- Under (C2), the Dirichlet series of `eulerConvolution α β α' β'` converges absolutely for
-- `Re s > 3/2` and is the Euler product of Oesterlé's factors there.
theorem hasProd_eulerFactor_convolution {α β α' β' : ℕ → ℂ}
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (eulerConvolution α β α' β') s ∧
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s)
        (LSeries (eulerConvolution α β α' β') s) := by
  have bA := fun q k hq (_ : k ≠ 0) => norm_linLocal_le (fun q hq => (hC2 q hq).1) q k hq
  have bB := fun q k hq (_ : k ≠ 0) => norm_linLocal_le (fun q hq => (hC2 q hq).2.1) q k hq
  have bA' := fun q k hq (_ : k ≠ 0) => norm_geomLocal_le (fun q hq => (hC2 q hq).2.2.1) q k hq
  have bB' := fun q k hq (_ : k ≠ 0) => norm_geomLocal_le (fun q hq => (hC2 q hq).2.2.2) q k hq
  have sA := ArithmeticFunction.LSeriesSummable_ofPrimePowerValues bA hs
  have sB := ArithmeticFunction.LSeriesSummable_ofPrimePowerValues bB hs
  have sA' := ArithmeticFunction.LSeriesSummable_ofPrimePowerValues bA' hs
  have sB' := ArithmeticFunction.LSeriesSummable_ofPrimePowerValues bB' hs
  have pA := ArithmeticFunction.LSeries_ofPrimePowerValues_eulerProduct_hasProd
    (fun q _ => linLocal_zero α q) bA hs
  have pB := ArithmeticFunction.LSeries_ofPrimePowerValues_eulerProduct_hasProd
    (fun q _ => linLocal_zero β q) bB hs
  have pA' := ArithmeticFunction.LSeries_ofPrimePowerValues_eulerProduct_hasProd
    (fun q _ => geomLocal_zero α' q) bA' hs
  have pB' := ArithmeticFunction.LSeries_ofPrimePowerValues_eulerProduct_hasProd
    (fun q _ => geomLocal_zero β' q) bB' hs
  have sAB := sA.convolution sB
  have sABA := sAB.convolution sA'
  refine ⟨sABA.convolution sB', ?_⟩
  rw [eulerConvolution, LSeries_convolution' sABA sB', LSeries_convolution' sAB sA',
    LSeries_convolution' sA sB]
  convert ((pA.mul pB).mul pA').mul pB' using 1
  funext q
  set x := (q : ℂ) ^ (-s)
  have hlt : (q : ℝ) ^ (1 / 2 - s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q.prop.one_lt) (by linarith)
  have hgeo : ∀ a : ℂ, ‖a‖ ≤ √q → ∑' k, (-a) ^ k * x ^ k = (1 + a * x)⁻¹ := by
    intro a ha
    have h1 := norm_coeff_mul_cpow_le q.prop ha s
    simp only [← mul_pow]
    rw [tsum_geometric_of_norm_lt_one (by rw [neg_mul, norm_neg]; linarith), neg_mul,
      sub_neg_eq_add]
  simp only [linLocal, geomLocal]
  rw [hgeo _ (hC2 q q.prop).2.2.1, hgeo _ (hC2 q q.prop).2.2.2, tsum_coeff_one_add,
    tsum_coeff_one_add, eulerFactor, div_eq_mul_inv, mul_inv]
  ring

-- If `G(s) = ∑ g_n n^{-s}` converges absolutely for `Re s > 3/2` and equals there the Euler product
-- of Oesterlé's factors, under (C2), then `g_n` is the `n`-th coefficient of
-- `eulerConvolution α β α' β'` for every `n ≠ 0`.
theorem eq_convolution_of_hasProd {g α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {n : ℕ} (hn : n ≠ 0) : g n = eulerConvolution α β α' β' n := by
  refine LSeries.eq_of_LSeries_eventually_eq
    (((hg 2 (by norm_num)).abscissaOfAbsConv_le).trans_lt (by simp))
    (((hasProd_eulerFactor_convolution hC2 (s := 2) (by norm_num)).1.abscissaOfAbsConv_le).trans_lt
      (by simp)) ?_ hn
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hxs : 3 / 2 < ((x : ℂ)).re := by rw [ofReal_re]; linarith
  exact (hprod x hxs).unique (hasProd_eulerFactor_convolution hC2 hxs).2

/-- **The Dirichlet coefficients of an Oesterlé Euler product at prime powers.** Let
`G(s) = ∑ g_n n^{-s}` (`LSeries g`) be absolutely convergent for `Re s > 3/2`, and equal there to
the Euler product of Oesterlé's factors
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` (`eulerFactor`),
where `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` for every prime `p` (Oesterlé's condition (C2)). Then for
every prime `p` and every `k ≥ 0`, `g_{p^k}` is the coefficient of `X^k` in
`(1 + α_p X)(1 + β_p X)(1 + α'_p X)⁻¹(1 + β'_p X)⁻¹` (`eulerFactorCoeff`).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1) and (C2) (p. 314), as used in
§3.5 (pp. 318–319): the comparison of the Dirichlet coefficients at the powers of `p`. -/
theorem lSeries_coeff_prime_pow_eq {g : ℕ → ℂ} {α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p ^ k) = eulerFactorCoeff (α p) (β p) (α' p) (β' p) k := by
  have hser : mk (fun k => eulerConvolution α β α' β' (p ^ k)) =
      (1 + C (α p) * X) * (1 + C (β p) * X) * mk (fun i => (-α' p) ^ i) *
        mk (fun i => (-β' p) ^ i) := by
    have hloc : ∀ e : ℕ → ℕ → ℂ, (∀ q, e q 0 = 1) →
        mk (fun k => ArithmeticFunction.ofPrimePowerValues e (p ^ k)) = mk (fun k => e p k) :=
      fun e he => by
        ext k
        rw [coeff_mk, coeff_mk]
        rcases eq_or_ne k 0 with rfl | hk
        · rw [pow_zero, (ArithmeticFunction.isMultiplicative_ofPrimePowerValues e).map_one, he]
        · exact ArithmeticFunction.ofPrimePowerValues_prime_pow e hp hk
    have hmkA : ∀ a : ℕ → ℂ, mk (fun k => linLocal a p k) = 1 + C (a p) * X := fun a => by
      ext k
      rw [coeff_mk, linLocal]
    rw [eulerConvolution, LSeries.mk_convolution_prime_pow _ _ hp,
      LSeries.mk_convolution_prime_pow _ _ hp, LSeries.mk_convolution_prime_pow _ _ hp,
      hloc _ (linLocal_zero α), hloc _ (linLocal_zero β), hloc _ (geomLocal_zero α'),
      hloc _ (geomLocal_zero β'), hmkA, hmkA]
    rfl
  rw [eq_convolution_of_hasProd hg hprod hC2 (pow_ne_zero _ hp.ne_zero), eulerFactorCoeff, ← hser,
    coeff_mk]

end OesterleFundamentalIdentity
end MetaMathlibExt
