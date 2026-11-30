/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerFactorShape
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Dirichlet coefficients of an Oesterlé Euler product at prime powers

Let `G(s) = ∑ g_n n^{-s}` be the Euler product `∏_p G_p(s)` of Oesterlé's factors
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` with
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` (condition (C2)) for `Re s > 3/2`. Then for every prime `p`
and `k ≥ 0`, `g_{p^k}` is the coefficient of `X^k` in
`(1 + α_p X)(1 + β_p X)(1 + α'_p X)⁻¹(1 + β'_p X)⁻¹`
(`MetaMathlibExt.OesterleFundamentalIdentity.eulerFactorCoeff`).

The proof writes the Euler product as the Dirichlet series of the convolution of four
multiplicative functions, with prime-power values the coefficients of `1 + α_p X`, `1 + β_p X`,
`(1 + α'_p X)⁻¹` and `(1 + β'_p X)⁻¹`. The coefficients are then compared by the uniqueness of
Dirichlet coefficients (`LSeries.eq_of_LSeries_eventually_eq`).

## Main results

* `MetaMathlibExt.OesterleFundamentalIdentity.lSeries_coeff_primePow_eq`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open PowerSeries Complex

-- The multiplicative function with value `e p k` at `p ^ k`.
private noncomputable def ofLocal (e : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else n.factorization.prod e

private lemma ofLocal_one (e : ℕ → ℕ → ℂ) : ofLocal e 1 = 1 := by
  simp [ofLocal]

private lemma ofLocal_mul (e : ℕ → ℕ → ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    ofLocal e (m * n) = ofLocal e m * ofLocal e n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp hmn]
    simp [ofLocal]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp hmn]
    simp [ofLocal]
  simp only [ofLocal, mul_ne_zero hm hn, hm, hn, ↓reduceIte]
  rw [Nat.factorization_mul_of_coprime hmn, Finsupp.prod_add_index_of_disjoint]
  rw [Nat.support_factorization, Nat.support_factorization]
  exact hmn.disjoint_primeFactors

private lemma ofLocal_prime_pow {e : ℕ → ℕ → ℂ} (he : ∀ p, e p 0 = 1) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : ofLocal e (p ^ k) = e p k := by
  simp [ofLocal, hp.ne_zero, hp.factorization_pow, Finsupp.prod_single_index (he p)]

-- `√(p ^ k) = √p ^ k`.
private lemma sqrt_pow_eq (p : ℝ) (hp : 0 ≤ p) (k : ℕ) : √(p ^ k) = √p ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt hp]

-- If `|e p k| ≤ √(p ^ k)` at prime powers, then `|f(n)| ≤ √n`.
private lemma norm_ofLocal_le {e : ℕ → ℕ → ℂ}
    (hb : ∀ p k, p.Prime → ‖e p k‖ ≤ √((p : ℝ) ^ k)) {n : ℕ} (hn : n ≠ 0) :
    ‖ofLocal e n‖ ≤ √(n : ℝ) := by
  have hsq : √(n : ℝ) = n.factorization.prod fun p k => √(((p ^ k : ℕ) : ℝ)) :=
    Nat.multiplicative_factorization (fun n : ℕ => √(n : ℝ))
      (fun x y _ => by push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _) (by simp) hn
  rw [hsq]
  simp only [ofLocal, hn, ↓reduceIte]
  rw [Finsupp.prod, Finsupp.prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [Nat.support_factorization] at hp
  push_cast
  exact hb p _ (Nat.prime_of_mem_primeFactors hp)

-- The convolution at a prime power.
private lemma convolution_prime_pow (F G : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    LSeries.convolution F G (p ^ k) = ∑ i ∈ Finset.range (k + 1), F (p ^ i) * G (p ^ (k - i)) := by
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.Embedding.coeFn_mk, Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

-- The prime-power values of a convolution form the product of the power series.
private lemma mk_convolution (F G : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    mk (fun k => LSeries.convolution F G (p ^ k)) =
      mk (fun k => F (p ^ k)) * mk (fun k => G (p ^ k)) := by
  ext k
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk fun k => F (p ^ k)) * coeff j (mk fun k => G (p ^ k))),
    convolution_prime_pow F G hp]
  simp [coeff_mk]

-- `(p ^ e)^s = (p^s)^e` for natural numbers.
private lemma natCast_pow_cpow (p e : ℕ) (s : ℂ) : ((p ^ e : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

-- The coefficients of `1 + aX`.
private lemma coeff_one_add_C_mul_X (a : ℂ) (k : ℕ) :
    coeff k (1 + C a * X : PowerSeries ℂ) = if k = 0 then 1 else if k = 1 then a else 0 := by
  rw [map_add, coeff_one, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k <;> simp

-- The Euler product and the summability of the Dirichlet series of `ofLocal e` for
-- `Re s > 3/2`, under `|e p k| ≤ √(p ^ k)`.
private lemma ofLocal_euler {e : ℕ → ℕ → ℂ} (he : ∀ p, e p 0 = 1)
    (hb : ∀ p k, p.Prime → ‖e p k‖ ≤ √((p : ℝ) ^ k)) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (ofLocal e) s ∧
      HasProd (fun p : Nat.Primes => ∑' k, e p k * ((p : ℂ) ^ (-s)) ^ k)
        (LSeries (ofLocal e) s) := by
  have hsum : LSeriesSummable (ofLocal e) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 3 / 2) hs ⟨1, fun n hn => ?_⟩
    rw [one_mul, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact norm_ofLocal_le hb hn
  refine ⟨hsum, ?_⟩
  have h := EulerProduct.eulerProduct_hasProd (f := LSeries.term (ofLocal e) s)
    (by rw [LSeries.term_of_ne_zero one_ne_zero, ofLocal_one]; simp)
    (fun {m n} hmn => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
        LSeries.term_of_ne_zero hn, ofLocal_mul e hmn, Nat.cast_mul, natCast_mul_natCast_cpow,
        mul_div_mul_comm])
    hsum.norm (by simp)
  rw [show LSeries (ofLocal e) s = ∑' n, LSeries.term (ofLocal e) s n from rfl]
  convert h using 2 with p
  refine tsum_congr fun k => ?_
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.prop.ne_zero), ofLocal_prime_pow he p.prop,
    natCast_pow_cpow, cpow_neg, inv_pow, div_eq_mul_inv]

-- The local factor of `1 + aX`: `∑ coeff_k (1 + aX) x^k = 1 + ax`.
private lemma tsum_coeff_one_add (a x : ℂ) :
    ∑' k, coeff k (1 + C a * X : PowerSeries ℂ) * x ^ k = 1 + a * x := by
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
    rw [coeff_one_add_C_mul_X]
    simp only [Finset.mem_range, not_lt] at hk
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega]]
  simp [Finset.sum_range_succ, coeff_one_add_C_mul_X]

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
theorem lSeries_coeff_primePow_eq {g : ℕ → ℂ} {α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p ^ k) = eulerFactorCoeff (α p) (β p) (α' p) (β' p) k := by
  -- the four local data and their multiplicative functions
  let eA : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a q k => coeff k (1 + C (a q) * X)
  let eG : (ℕ → ℂ) → ℕ → ℕ → ℂ := fun a q k => (-a q) ^ k
  have heA : ∀ a q, eA a q 0 = 1 := fun a q => by simp [eA, coeff_one_add_C_mul_X]
  have heG : ∀ a q, eG a q 0 = 1 := fun a q => by simp [eG]
  have hbA : ∀ a : ℕ → ℂ, (∀ q, q.Prime → ‖a q‖ ≤ √q) →
      ∀ q k, q.Prime → ‖eA a q k‖ ≤ √((q : ℝ) ^ k) := by
    intro a ha q k hq
    have h1 : (1 : ℝ) ≤ √((q : ℝ) ^ k) :=
      Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast hq.one_lt.le))
    simp only [eA, coeff_one_add_C_mul_X]
    rcases k with _ | _ | k
    · simp
    · simpa using ha q hq
    · simp only [show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, ↓reduceIte, norm_zero]
      linarith
  have hbG : ∀ a : ℕ → ℂ, (∀ q, q.Prime → ‖a q‖ ≤ √q) →
      ∀ q k, q.Prime → ‖eG a q k‖ ≤ √((q : ℝ) ^ k) := by
    intro a ha q k hq
    rw [sqrt_pow_eq _ (Nat.cast_nonneg q), norm_pow, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha q hq) k
  set A := ofLocal (eA α)
  set B := ofLocal (eA β)
  set A' := ofLocal (eG α')
  set B' := ofLocal (eG β')
  set h := LSeries.convolution (LSeries.convolution (LSeries.convolution A B) A') B'
  have hα : ∀ q, q.Prime → ‖α q‖ ≤ √q := fun q hq => (hC2 q hq).1
  have hβ : ∀ q, q.Prime → ‖β q‖ ≤ √q := fun q hq => (hC2 q hq).2.1
  have hα' : ∀ q, q.Prime → ‖α' q‖ ≤ √q := fun q hq => (hC2 q hq).2.2.1
  have hβ' : ∀ q, q.Prime → ‖β' q‖ ≤ √q := fun q hq => (hC2 q hq).2.2.2
  -- `L(h, s)` is the Euler product of Oesterlé's factors for `Re s > 3/2`
  have hEuler : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable h s ∧
      HasProd (fun q : Nat.Primes => eulerFactor α β α' β' q s) (LSeries h s) := by
    intro s hs
    obtain ⟨sA, pA⟩ := ofLocal_euler (heA α) (hbA α hα) hs
    obtain ⟨sB, pB⟩ := ofLocal_euler (heA β) (hbA β hβ) hs
    obtain ⟨sA', pA'⟩ := ofLocal_euler (heG α') (hbG α' hα') hs
    obtain ⟨sB', pB'⟩ := ofLocal_euler (heG β') (hbG β' hβ') hs
    have sAB := sA.convolution sB
    have sABA := sAB.convolution sA'
    refine ⟨sABA.convolution sB', ?_⟩
    rw [LSeries_convolution' sABA sB', LSeries_convolution' sAB sA', LSeries_convolution' sA sB]
    convert ((pA.mul pB).mul pA').mul pB' using 1
    funext q
    set x := (q : ℂ) ^ (-s)
    have hlt : (q : ℝ) ^ (1 / 2 - s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q.prop.one_lt) (by linarith)
    have hgeo : ∀ a : ℂ, ‖a‖ ≤ √q → ∑' k, eG (fun _ => a) q k * x ^ k = (1 + a * x)⁻¹ := by
      intro a ha
      have h1 := norm_coeff_mul_cpow_le q.prop ha s
      simp only [eG, ← mul_pow]
      rw [tsum_geometric_of_norm_lt_one (by rw [neg_mul, norm_neg]; linarith), neg_mul,
        sub_neg_eq_add]
    have hga := hgeo (α' q) (hα' q q.prop)
    have hgb := hgeo (β' q) (hβ' q q.prop)
    simp only [eG] at hga hgb ⊢
    rw [hga, hgb, tsum_coeff_one_add, tsum_coeff_one_add, eulerFactor, div_eq_mul_inv, mul_inv]
    ring
  -- comparison of the Dirichlet coefficients
  have hgh : g (p ^ k) = h (p ^ k) := by
    refine LSeries.eq_of_LSeries_eventually_eq
      (((hg 2 (by norm_num)).abscissaOfAbsConv_le).trans_lt (by simp))
      ((((hEuler 2 (by norm_num)).1).abscissaOfAbsConv_le).trans_lt (by simp)) ?_
      (pow_ne_zero _ hp.ne_zero)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hxs : 3 / 2 < ((x : ℂ)).re := by rw [ofReal_re]; linarith
    exact (hprod x hxs).unique (hEuler x hxs).2
  -- the coefficient of `h` at `p ^ k`
  have hser : mk (fun k => h (p ^ k)) =
      (1 + C (α p) * X) * (1 + C (β p) * X) * mk (fun i => (-α' p) ^ i) *
        mk (fun i => (-β' p) ^ i) := by
    have hloc : ∀ e : ℕ → ℕ → ℂ, (∀ q, e q 0 = 1) →
        mk (fun k => ofLocal e (p ^ k)) = mk (fun k => e p k) := fun e he => by
      ext k
      rw [coeff_mk, coeff_mk, ofLocal_prime_pow he hp]
    have hmkA : ∀ a : ℕ → ℂ, mk (fun k => eA a p k) = 1 + C (a p) * X := fun a => by
      ext k
      rw [coeff_mk]
    rw [mk_convolution _ _ hp, mk_convolution _ _ hp, mk_convolution _ _ hp, hloc _ (heA α),
      hloc _ (heA β), hloc _ (heG α'), hloc _ (heG β'), hmkA, hmkA]
  rw [hgh, eulerFactorCoeff, ← hser, coeff_mk]

end OesterleFundamentalIdentity
end MetaMathlibExt
