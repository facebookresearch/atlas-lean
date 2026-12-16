/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
public import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKind
import MathlibExt.NumberTheory.Bernoulli.BernoulliSecondKindStirling
import MathlibExt.NumberTheory.BernoulliSecondKindBernoulliSecondEqNegSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.Log
import MathlibExt.Combinatorics.Enumerative.StirlingDescPochhammer

/-!
# Bernoulli numbers of the second kind as a signed Stirling sum

We substitute the formal logarithm into the shifted exponential series and read off its
coefficients using the signed Stirling numbers of the first kind. For natural numbers `r >= 1`
and `n`, we also evaluate the sum of signed Stirling numbers of order `n` with weights `1/(k+r)`
by expanding the shifted power in falling factorials before applying a rational coefficient map.

For natural numbers `1 ≤ k ≤ n`, composing the Stirling exponential generating function
with the formal logarithm also evaluates the shifted convolution in Farhi's Theorem 13.

## References

* Bakir Farhi, *Formulas Involving Bernoulli and Stirling Numbers of Both Kinds*,
  Journal of Integer Sequences 28 (2025), Article 25.2.6, pp. 1–16, Proposition 11 and
  Theorem 19 (pp. 14–15).
  The shifted convolution is Theorem 13 (pp. 9–10).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Farhi/farhi26.html
* Steven M. Roman and Gian-Carlo Rota, *The umbral calculus*, Advances in Mathematics
  27 (1978), pp. 95–188, §9, p. 145. Farhi credits them with the Stirling sum.
* Steven Roman, *The Umbral Calculus*, Academic Press, 1984, §3.2, pp. 113–114,
  for the normalization and the integral of the falling factorial used in Farhi's proof.
  Here the rational coefficient map implements that integral without analytic machinery.
* `MathlibExt.Combinatorics.Enumerative.StirlingDescPochhammer`,
  `descPochhammer_eq_sum_signedStirlingFirst`, supplies the monomial expansion over the integers.
-/

namespace MathlibExt.NumberTheory.BernoulliSecondKindWanted

open MetaMathlibExt

section

open PowerSeries

-- The shifted exponential composed with the logarithm is the second-kind generating function.
private theorem subst_exp_shift_log :
    (mk fun k : ℕ => (1 : ℚ) / (k + 1).factorial).subst (log ℚ) =
      bernoulliSecondPowerSeries := by
  have hlog : log ℚ = X * mk fun k : ℕ => (-1 : ℚ) ^ k / (k + 1) := by
    simpa [pow_succ, Nat.cast_add] using sub_const_eq_X_mul_shift (log ℚ)
  have hexp : exp ℚ - 1 = X * mk fun k : ℕ => (1 : ℚ) / (k + 1).factorial := by
    simpa [coeff_exp] using sub_const_eq_X_mul_shift (exp ℚ)
  have hne : log ℚ ≠ 0 := by
    intro h
    have hc := congrArg (coeff 1) h
    norm_num at hc
  apply mul_left_cancel₀ hne
  calc
    log ℚ * (mk fun k : ℕ => (1 : ℚ) / (k + 1).factorial).subst (log ℚ) =
        (exp ℚ - 1).subst (log ℚ) := by
      rw [hexp, subst_mul HasSubst.log, subst_X HasSubst.log]
    _ = X := by
      rw [subst_sub HasSubst.log, subst_exp_log, ← coe_substAlgHom HasSubst.log, map_one]
      simp
    _ = log ℚ * bernoulliSecondPowerSeries := by
      have hmul : bernoulliSecondPowerSeries *
          (mk fun n => (-1 : ℚ) ^ n / (n + 1)) = 1 :=
        PowerSeries.inv_mul_cancel _ (by simp)
      rw [hlog, mul_assoc, mul_comm (mk _) bernoulliSecondPowerSeries, hmul, mul_one]

/-- **Bernoulli numbers of the second kind via Stirling numbers of the first kind.** Let $B_m^*$
be the Bernoulli numbers of the second kind and $s(m, j)$ the signed Stirling numbers of the
first kind. For every natural number $n$,
$$B_n^* = \sum_{i=0}^{n} \frac{s(n, i)}{i+1}.$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Proposition 11. -/
public theorem bernoulliSecond_eq_sum (n : ℕ) :
    MetaMathlibExt.bernoulliSecond n =
      ∑ i ∈ Finset.range (n + 1),
        (MetaMathlibExt.signedStirlingFirst n i : ℚ) / (i + 1) := by
  rw [bernoulliSecond_eq, ← subst_exp_shift_log, coeff_subst' HasSubst.log]
  simp only [coeff_mk, smul_eq_mul, coeff_log_pow]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra h
    have hk' : n < k := by omega
    exact hk (by simp [signedStirlingFirst_eq_zero_of_lt hk'])


end

open Finset Polynomial

-- Integrate rational polynomials formally from zero to one, coefficient by coefficient.
private noncomputable def unitIntervalMoment : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun j => ((j : ℚ) + 1)⁻¹ • LinearMap.id

private theorem unitIntervalMoment_C_mul_X_pow (a : ℚ) (j : ℕ) :
    unitIntervalMoment (C a * X ^ j) = a / (j + 1) := by
  rw [C_mul_X_pow_eq_monomial, unitIntervalMoment, lsum_apply, sum_monomial_index]
  · simp [div_eq_mul_inv, mul_comm]
  · simp

private theorem descPochhammer_rat_expansion (n : ℕ) :
    descPochhammer ℚ n = ∑ k ∈ range (n + 1), C (signedStirlingFirst n k : ℚ) * X ^ k := by
  simpa only [map_sum, Polynomial.coe_mapRingHom, descPochhammer_map, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Int.coe_castRingHom]
    using congrArg (Polynomial.mapRingHom (Int.castRingHom ℚ))
      (descPochhammer_eq_sum_signedStirlingFirst n)

-- The evaluation identity on all natural numbers determines the rational polynomial.
private theorem X_pow_eq_sum_stirlingSecond (d : ℕ) :
    (X : ℚ[X]) ^ d = ∑ k ∈ range (d + 1), C (Nat.stirlingSecond d k : ℚ) * descPochhammer ℚ k := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨m, rfl⟩
  simpa only [Set.mem_ofPred_eq, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.cast_pow, Nat.cast_sum, Nat.cast_mul]
    using congrArg (fun z : ℕ => (z : ℚ)) (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m d)

/-- **Sums of signed Stirling numbers of the first kind with shifted reciprocal weights.** Let
$s(m, j)$ be the signed Stirling numbers of the first kind, $S(m, j)$ the Stirling numbers of
the second kind and $B_m^*$ the Bernoulli numbers of the second kind. Let $r \ge 1$ and $n$ be
natural numbers, and for $0 \le k \le r - 1$ set
$\lambda_{r,n,k} = \sum_{l=0}^{r-1-k} \binom{r-1}{l} \, S(r-1-l, k) \, n^l$ (with $0^0 = 1$).
Then
$$\sum_{k=0}^{n} \frac{s(n, k)}{k + r} = \sum_{k=0}^{r-1} \lambda_{r,n,k} \, B_{n+k}^*.$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Theorem 19. -/
public theorem sum_signed_div_add (r n : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range (n + 1),
        (MetaMathlibExt.signedStirlingFirst n k : ℚ) / (k + r) =
      ∑ k ∈ Finset.range r,
        (∑ l ∈ Finset.range (r - k), (Nat.choose (r - 1) l : ℚ) *
          (Nat.stirlingSecond (r - 1 - l) k : ℚ) * (n : ℚ) ^ l) *
        MetaMathlibExt.bernoulliSecond (n + k) := by
  let s := r - 1
  have hrs : r = s + 1 := by omega
  have hshift (j : ℕ) :
      descPochhammer ℚ n * (X - (n : ℚ[X])) ^ j =
        ∑ k ∈ range (j + 1), C (Nat.stirlingSecond j k : ℚ) * descPochhammer ℚ (n + k) := by
    have h := congrArg (fun p : ℚ[X] => p.comp (X - (n : ℚ[X]))) (X_pow_eq_sum_stirlingSecond j)
    simp only [X_pow_comp, Polynomial.sum_comp, C_mul_comp] at h
    rw [h, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, descPochhammer_mul]
  have hbern (j : ℕ) : unitIntervalMoment (descPochhammer ℚ j) = bernoulliSecond j := by
    rw [descPochhammer_rat_expansion, map_sum, bernoulliSecond_eq_sum]
    simp only [unitIntervalMoment_C_mul_X_pow]
  let weight (l k : ℕ) : ℚ := (s.choose l : ℚ) * (Nat.stirlingSecond (s - l) k : ℚ) * (n : ℚ) ^ l
  calc
    _ = unitIntervalMoment (descPochhammer ℚ n * X ^ s) := by
      rw [descPochhammer_rat_expansion, sum_mul, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← pow_add, unitIntervalMoment_C_mul_X_pow, Nat.cast_add, hrs, Nat.cast_add,
        Nat.cast_one, add_assoc]
    _ = ∑ l ∈ range (s + 1), ∑ k ∈ range (s - l + 1), weight l k * bernoulliSecond (n + k) := by
      have hpow : (X : ℚ[X]) ^ s =
          ∑ l ∈ range (s + 1), (n : ℚ[X]) ^ l * (X - (n : ℚ[X])) ^ (s - l) *
            (s.choose l : ℚ[X]) := by
        have hX : (n : ℚ[X]) + (X - (n : ℚ[X])) = X := by ring
        calc
          (X : ℚ[X]) ^ s = ((n : ℚ[X]) + (X - (n : ℚ[X]))) ^ s := congrArg (· ^ s) hX.symm
          _ = _ := add_pow _ _ _
      rw [hpow, mul_sum, map_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_comm ((n : ℚ[X]) ^ l), mul_assoc, ← mul_assoc (descPochhammer ℚ n), hshift,
        sum_mul, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← C_eq_natCast, ← C_eq_natCast, ← map_pow, ← map_mul]
      rw [mul_right_comm, ← map_mul, ← Polynomial.smul_eq_C_mul, map_smul, hbern]
      simp only [smul_eq_mul, weight]
      ring
    _ = _ := by
      have hzero (l k : ℕ) (h : s - l < k) : weight l k * bernoulliSecond (n + k) = 0 := by
        simp [weight, Nat.stirlingSecond_eq_zero_of_lt h]
      have hext (l : ℕ) :
          ∑ k ∈ range (s - l + 1), weight l k * bernoulliSecond (n + k) =
            ∑ k ∈ range (s + 1), weight l k * bernoulliSecond (n + k) := by
        apply sum_subset (range_mono (by omega))
        intro k _ hk
        exact hzero l k (by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hk)
      simp_rw [hext]
      rw [sum_comm, ← hrs]
      refine sum_congr rfl fun k hk => ?_
      rw [sum_mul]
      symm
      apply sum_subset (range_mono (Nat.sub_le _ _))
      intro l hl hkl
      exact hzero l k (by simp only [mem_range, not_lt] at hk hl hkl; omega)

/-- **Shifted Stirling convolution as a Bernoulli number of the second kind.** Let $s(m, j)$ be
the signed Stirling numbers of the first kind, $S(m, j)$ the Stirling numbers of the second kind
and $B_m^*$ the Bernoulli numbers of the second kind. For all natural numbers $n$ and $k$ with
$1 \le k \le n$,
$$\sum_{i=k}^{n} \frac{s(n-1, i-1) \, S(i, k)}{i} = \frac{1}{n} \binom{n}{k} \, B_{n-k}^*.$$

Source: Bakir Farhi, "Formulas Involving Bernoulli and
Stirling Numbers of Both Kinds", Theorem 13. -/
public theorem sum_signed_stirlingSecond_div (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (MetaMathlibExt.signedStirlingFirst (n - 1) (i - 1) : ℚ) *
          (Nat.stirlingSecond i k : ℚ) / i =
      (1 / (n : ℚ)) * (Nat.choose n k : ℚ) *
        MetaMathlibExt.bernoulliSecond (n - k) := by
  obtain _ | k := k
  · omega
  obtain _ | n := n
  · omega
  have hkn' : k ≤ n := by omega
  let E := PowerSeries.exp ℚ - 1
  let B := PowerSeries.mk fun j : ℕ => (1 : ℚ) / (j + 1).factorial
  have hE : E = PowerSeries.X * B := by
    simpa [E, B, PowerSeries.coeff_exp] using
      PowerSeries.sub_const_eq_X_mul_shift (PowerSeries.exp ℚ)
  have hsubstE : E.subst (PowerSeries.log ℚ) = PowerSeries.X := by
    dsimp only [E]
    rw [PowerSeries.subst_sub PowerSeries.HasSubst.log, PowerSeries.subst_exp_log,
      ← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log, map_one]
    simp
  have hcoef (j : ℕ) : PowerSeries.coeff j (E ^ k * B) =
      (Nat.stirlingSecond (j + 1) (k + 1) : ℚ) * (k + 1).factorial / (j + 1).factorial := by
    have hpow : E ^ (k + 1) = PowerSeries.X * (E ^ k * B) := by
      calc
        _ = E ^ k * (PowerSeries.X * B) := by rw [pow_succ, ← hE]
        _ = _ := by ac_rfl
    rw [← PowerSeries.coeff_succ_X_mul j, ← hpow]
    exact coeff_exp_sub_one_pow (j + 1) (k + 1)
  have hsubst : (E ^ k * B).subst (PowerSeries.log ℚ) =
      PowerSeries.X ^ k * bernoulliSecondPowerSeries := by
    have hB : B.subst (PowerSeries.log ℚ) = bernoulliSecondPowerSeries := subst_exp_shift_log
    rw [PowerSeries.subst_mul PowerSeries.HasSubst.log,
      PowerSeries.subst_pow PowerSeries.HasSubst.log, hsubstE, hB]
  have hsum : (∑ j ∈ Finset.Icc k n, PowerSeries.coeff j (E ^ k * B) *
      PowerSeries.coeff n ((PowerSeries.log ℚ) ^ j)) =
      PowerSeries.coeff (n - k) bernoulliSecondPowerSeries := by
    rw [← PowerSeries.coeff_X_pow_mul bernoulliSecondPowerSeries k (n - k),
      Nat.sub_add_cancel hkn', ← hsubst, PowerSeries.coeff_subst' PowerSeries.HasSubst.log]
    simp only [smul_eq_mul]
    symm
    apply finsum_eq_sum_of_support_subset
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · by_contra! hjk
      exact hj (by simp [hcoef, Nat.stirlingSecond_eq_zero_of_lt (by omega : j + 1 < k + 1)])
    · by_contra! hjn
      exact hj (by simp [coeff_log_pow, signedStirlingFirst_eq_zero_of_lt hjn])
  have hscale : ((n.factorial : ℚ) / (k + 1).factorial) *
      PowerSeries.coeff (n - k) bernoulliSecondPowerSeries =
      (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1).choose (k + 1) : ℚ) * bernoulliSecond (n - k) := by
    rw [Nat.cast_choose ℚ (by omega : k + 1 ≤ n + 1), bernoulliSecond_eq,
      Nat.add_sub_add_right, Nat.factorial_succ n]
    push_cast
    field_simp
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
  calc
    _ = ∑ j ∈ Finset.Icc k n, ((n.factorial : ℚ) / (k + 1).factorial) *
        (PowerSeries.coeff j (E ^ k * B) * PowerSeries.coeff n ((PowerSeries.log ℚ) ^ j)) := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro i hi l hl h
        simp only [Finset.mem_Icc] at hi hl
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hi' : i - 1 + 1 = i := by have := (Finset.mem_Icc.mp hi).1; omega
        rw [hcoef, coeff_log_pow, Nat.factorial_succ (i - 1), ← hi']
        push_cast
        field_simp
    _ = _ := by rw [← Finset.mul_sum, hsum, hscale]

end MathlibExt.NumberTheory.BernoulliSecondKindWanted
