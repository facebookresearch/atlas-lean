/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Poisson renewal likelihood with exact proportional reporting

The renewal exposure and likelihood for Poisson renewal models, their reporting-corrected
forms, and the maximum likelihood estimator of the reproduction number, including the
generation-grouped branching-process reduction and the reporting-corrected maximum.

Source: Laura F. White and Marcello Pagano, "Reporting errors in infectious disease outbreaks,
with an application to Pandemic Influenza A/H1N1", Epidemiologic Perspectives & Innovations
7:12 (2010), Methods, equations (1)–(3) and "Estimation of R₀",
https://doi.org/10.1186/1742-5573-7-12.
-/

@[expose] public section

namespace WantedExt.Biology.ThinnedPoissonRenewalWanted

open scoped BigOperators NNReal

/-- The renewal exposure on day t, Λ_t = Σ_{j=1}^{min(k,t)} p_j N_{t-j}: the
serial-interval-weighted count of earlier cases, the initial cases N_0 included and no cases
before day 0. -/
noncomputable def renewalExposure (k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ) (t : ℕ) : ℝ≥0 :=
  ∑ j ∈ Finset.Icc 1 (min k t), p j * N (t - j)

/-- Likelihood conditional on the initial count `N 0`, formed from successive conditional
Poisson masses with mean `R * renewalExposure k p N t`. Each rate uses the realized past;
the daily counts need not be unconditionally independent. -/
noncomputable def renewalLikelihood (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ) (R : ℝ≥0) : ℝ :=
  ∏ t ∈ Finset.Icc 1 T,
    (ProbabilityTheory.poissonMeasure (R * renewalExposure k p N t)).real {N t}

/-- Λ̃_t = Σ_{j=1}^{min(k,t)} p_j M_{t-j}/q_{t-j}, the renewal exposure with each count replaced by
the observed count over its reporting fraction (day 0 included). -/
noncomputable def reportedExposure (k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (min k t), (p j : ℝ) * (M (t - j) / q (t - j))

/-- Likelihood after exact proportional reporting correction: the product over t = 1, …, T of
exp(−R L_t) (R L_t)^(M_t/q_t) / ⌊M_t/q_t⌋!, with L_t the reported exposure. On the reporting
hypothesis, `M t / q t` is the natural count `N t`, so the natural floor in the factorial is exact.
Outside that domain this totalized expression has no asserted likelihood interpretation. -/
noncomputable def reportedLikelihood (T k : ℕ) (p : ℕ → ℝ≥0) (M q : ℕ → ℝ) (R : ℝ) : ℝ :=
  ∏ t ∈ Finset.Icc 1 T,
    Real.exp (-(R * reportedExposure k p M q t)) *
      (R * reportedExposure k p M q t) ^ (M t / q t) / (Nat.factorial ⌊M t / q t⌋₊ : ℝ)

private theorem likelihood_eq_poisson_prod (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (R : ℝ≥0) :
    renewalLikelihood T k p N R =
      ∏ t ∈ Finset.Icc 1 T,
        Real.exp (-(R * renewalExposure k p N t : ℝ≥0)) *
          (R * renewalExposure k p N t : ℝ≥0) ^ N t / (Nat.factorial (N t) : ℝ) := by
  simp only [renewalLikelihood]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact ProbabilityTheory.poissonMeasure_real_singleton _ _

private theorem likelihood_eq_factored (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (R : ℝ≥0) :
    renewalLikelihood T k p N R =
      Real.exp (-(R : ℝ) * ∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ)) *
        ((R : ℝ) ^ (∑ t ∈ Finset.Icc 1 T, N t) *
          ∏ t ∈ Finset.Icc 1 T, (((renewalExposure k p N t : ℝ≥0) : ℝ) ^ N t)) /
        ∏ t ∈ Finset.Icc 1 T, (Nat.factorial (N t) : ℝ) := by
  rw [likelihood_eq_poisson_prod, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  congr 1
  congr 1
  · rw [← Real.exp_sum]
    congr 1
    have hsum : (∑ t ∈ Finset.Icc 1 T, ((R * renewalExposure k p N t : ℝ≥0) : ℝ))
        = (R : ℝ) * ∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [NNReal.coe_mul]
    rw [Finset.sum_neg_distrib, hsum, neg_mul]
  · simp only [mul_pow, NNReal.coe_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem scalar_mle_le (S : ℝ) (hS : 0 < S) (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (-r * S) * (r ^ n * D)
      ≤ Real.exp (-(n : ℝ)) * (((n : ℝ) / S) ^ n * D) := by
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, Nat.cast_zero, neg_zero, Real.exp_zero, one_mul]
    have hexp : Real.exp (-r * S) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (le_of_lt hS))
    calc Real.exp (-r * S) * D ≤ 1 * D := mul_le_mul_of_nonneg_right hexp hD
      _ = D := one_mul D
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnR : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hSne : S ≠ 0 := ne_of_gt hS
    set u : ℝ := r * S / (n : ℝ) with hu
    have hurnn : 0 ≤ u := by
      rw [hu]
      exact div_nonneg (mul_nonneg hr (le_of_lt hS)) (le_of_lt hn_pos)
    have hexp1 : u ≤ Real.exp (u - 1) := by
      have h := Real.add_one_le_exp (u - 1)
      simpa using h
    have hmul : u * Real.exp (1 - u) ≤ Real.exp (u - 1) * Real.exp (1 - u) :=
      mul_le_mul_of_nonneg_right hexp1 (Real.exp_nonneg _)
    have hexpcancel : Real.exp (u - 1) * Real.exp (1 - u) = 1 := by
      have h0 : (u - 1) + (1 - u) = 0 := by ring
      rw [← Real.exp_add, h0, Real.exp_zero]
    have hw1 : u * Real.exp (1 - u) ≤ 1 := by
      calc u * Real.exp (1 - u) ≤ Real.exp (u - 1) * Real.exp (1 - u) := hmul
        _ = 1 := hexpcancel
    have hw0 : 0 ≤ u * Real.exp (1 - u) := mul_nonneg hurnn (Real.exp_nonneg _)
    have hpow : (u * Real.exp (1 - u)) ^ n ≤ 1 := pow_le_one₀ hw0 hw1
    have hru : ((n : ℝ) / S) * u = r := by
      rw [hu]
      field_simp
    have hNu : (n : ℝ) * (1 - u) = (n : ℝ) - r * S := by
      rw [hu]
      field_simp
    have hexpN : (Real.exp (1 - u)) ^ n = Real.exp ((n : ℝ) * (1 - u)) :=
      (Real.exp_nat_mul _ _).symm
    have key : Real.exp (-r * S) * r ^ n
        = (Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n) * (u * Real.exp (1 - u)) ^ n := by
      have e1 : ((n : ℝ) / S) ^ n * u ^ n = r ^ n := by rw [← mul_pow, hru]
      have e2 : Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) - r * S) = Real.exp (-r * S) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have e3 : (Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n)
          * (u ^ n * Real.exp ((n : ℝ) - r * S))
          = (Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) - r * S))
            * (((n : ℝ) / S) ^ n * u ^ n) := by ring
      rw [mul_pow, hexpN, hNu, e3, e1, e2]
    have hnonneg : (0 : ℝ) ≤ Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n :=
      mul_nonneg (Real.exp_nonneg _)
        (pow_nonneg (div_nonneg (le_of_lt hn_pos) (le_of_lt hS)) _)
    have hle : Real.exp (-r * S) * r ^ n ≤ Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n := by
      calc Real.exp (-r * S) * r ^ n
          = (Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n)
            * (u * Real.exp (1 - u)) ^ n := key
        _ ≤ (Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n) * 1 :=
            mul_le_mul_of_nonneg_left hpow hnonneg
        _ = Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n := mul_one _
    calc Real.exp (-r * S) * (r ^ n * D)
        = (Real.exp (-r * S) * r ^ n) * D := by ring
      _ ≤ (Real.exp (-(n : ℝ)) * ((n : ℝ) / S) ^ n) * D :=
          mul_le_mul_of_nonneg_right hle hD
      _ = Real.exp (-(n : ℝ)) * (((n : ℝ) / S) ^ n * D) := by ring

private theorem rhat_coe (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ) :
    ((((∑ t ∈ Finset.Icc 1 T, (N t : ℝ≥0))
      / (∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t) : ℝ≥0)) : ℝ)
      = ((∑ t ∈ Finset.Icc 1 T, N t : ℕ) : ℝ) /
        (∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ)) := by
  rw [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_sum]
  congr 1
  simp only [NNReal.coe_natCast]
  rw [← Nat.cast_sum]

private theorem exposure_sum_pos (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hExposure : 0 < ∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t) :
    (0 : ℝ) < ∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ) := by
  rw [← NNReal.coe_sum]
  exact_mod_cast hExposure

private theorem exposure_eq_pred_of_p1 (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hp : ∑ j ∈ Finset.Icc 1 k, p j = 1) (hp1 : p 1 = 1)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
    renewalExposure k p N t = (N (t - 1) : ℝ≥0) := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [Finset.Icc_eq_empty_of_lt zero_lt_one] at hp
      simp at hp
    · exact hpos
  have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have hsum0 : ∑ j ∈ (Finset.Icc 1 k).erase 1, p j = 0 := by
    have h := Finset.add_sum_erase (Finset.Icc 1 k) p h1mem
    rw [hp, hp1] at h
    have hR : (1 : ℝ) + ((∑ j ∈ (Finset.Icc 1 k).erase 1, p j : ℝ≥0) : ℝ) = 1 := by
      exact_mod_cast h
    have hx0 : ((∑ j ∈ (Finset.Icc 1 k).erase 1, p j : ℝ≥0) : ℝ) = 0 := by linarith
    exact NNReal.coe_eq_zero.mp hx0
  have hall : ∀ j ∈ (Finset.Icc 1 k).erase 1, p j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => zero_le)).mp hsum0
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have hmin1 : 1 ∈ Finset.Icc 1 (min k t) :=
    Finset.mem_Icc.mpr ⟨le_rfl, le_min hk ht1⟩
  have h0 : ∀ j ∈ Finset.Icc 1 (min k t), j ≠ 1 → p j * (N (t - j) : ℝ≥0) = 0 := by
    intro j hj hjne
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ min k t := (Finset.mem_Icc.mp hj).2
    have hjk : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, le_trans hj2 (Nat.min_le_left _ _)⟩
    have hpj : p j = 0 := hall j (Finset.mem_erase.mpr ⟨hjne, hjk⟩)
    rw [hpj, zero_mul]
  simp only [renewalExposure]
  rw [Finset.sum_eq_single_of_mem 1 hmin1 h0, hp1, one_mul]

private theorem likelihood_le_at_rhat (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hExposure : 0 < ∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t) (R : ℝ≥0) :
    renewalLikelihood T k p N R ≤ renewalLikelihood T k p N
      ((∑ t ∈ Finset.Icc 1 T, (N t : ℝ≥0))
        / (∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t)) := by
  rw [likelihood_eq_factored, likelihood_eq_factored]
  have hC : (0 : ℝ) < ∏ t ∈ Finset.Icc 1 T, (Nat.factorial (N t) : ℝ) :=
    Finset.prod_pos (fun t _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [div_le_div_iff_of_pos_right hC]
  have hS : (0 : ℝ) < ∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ) :=
    exposure_sum_pos T k p N hExposure
  have hSne : (∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ)) ≠ 0 :=
    ne_of_gt hS
  have hD : (0 : ℝ) ≤ ∏ t ∈ Finset.Icc 1 T, (((renewalExposure k p N t : ℝ≥0) : ℝ) ^ N t) :=
    Finset.prod_nonneg (fun t _ => pow_nonneg (by positivity) _)
  have hRhat := rhat_coe T k p N
  rw [hRhat]
  conv_rhs => rw [neg_mul, div_mul_cancel₀ _ hSne]
  exact scalar_mle_le _ hS _ _ hD _ (by positivity)

/-- **Poisson renewal likelihood and its reporting-corrected maximum likelihood estimator.**
In the initial outbreak model with homogeneous mixing and unlimited susceptibles, the
serial-interval probabilities are nonnegative and sum to one on days `1, …, k`. The conditional
Poisson model is encoded by `renewalLikelihood`, whose means depend on the realized past.
For known serial intervals and positive total renewal exposure, the ratio of total new cases
on days `1, …, T` to total exposure maximizes this likelihood over all `R ≥ 0`, including zero.
If `p 1 = 1`, it reduces to the generation-grouped branching-process estimator.

With known positive reporting fractions and the exact relation `M t = q t * N t`, corrected
counts are integral, the substituted means and likelihood agree with the complete-data
ones, and the corrected ratio is the same maximizing estimator. Reporting assumptions cover
day zero because the initial cases contribute to the means. Observed values are real so that
exact proportional reporting does not impose an additional divisibility restriction.

Source: Laura F. White and Marcello Pagano, "Reporting errors in infectious disease outbreaks,
with an application to Pandemic Influenza A/H1N1", Epidemiologic Perspectives & Innovations
7:12 (2010), Methods, equations (1)–(3) and "Estimation of R₀",
https://doi.org/10.1186/1742-5573-7-12. -/
public theorem renewalLikelihood_max_reporting (T k : ℕ) (p : ℕ → ℝ≥0) (N : ℕ → ℕ)
    (hp : ∑ j ∈ Finset.Icc 1 k, p j = 1)
    (hExposure : 0 < ∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t) :
    let Rhat : ℝ≥0 := (∑ t ∈ Finset.Icc 1 T, (N t : ℝ≥0)) /
      (∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t)
    (∀ R : ℝ≥0,
      renewalLikelihood T k p N R =
        ∏ t ∈ Finset.Icc 1 T,
          Real.exp (-(R * renewalExposure k p N t : ℝ≥0)) *
            (R * renewalExposure k p N t : ℝ≥0) ^ N t / (Nat.factorial (N t) : ℝ)) ∧
    (∀ R : ℝ≥0, renewalLikelihood T k p N R ≤ renewalLikelihood T k p N Rhat) ∧
    (p 1 = 1 → (Rhat : ℝ) = (∑ t ∈ Finset.Icc 1 T, (N t : ℝ)) /
      (∑ t ∈ Finset.Icc 1 T, (N (t - 1) : ℝ))) ∧
    (∀ (M q : ℕ → ℝ), (∀ t ≤ T, 0 < q t) →
      (∀ t ≤ T, M t = q t * (N t : ℝ)) →
      let Rtilde := (∑ t ∈ Finset.Icc 1 T, M t / q t) /
        (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t)
      (∀ t ≤ T, M t / q t = (N t : ℝ) ∧ ⌊M t / q t⌋₊ = N t) ∧
      (∀ t ∈ Finset.Icc 1 T,
        reportedExposure k p M q t = (renewalExposure k p N t : ℝ)) ∧
      0 < (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t) ∧
      0 ≤ Rtilde ∧ Rtilde = (Rhat : ℝ) ∧
      (∀ R : ℝ≥0, reportedLikelihood T k p M q R = renewalLikelihood T k p N R) ∧
      (∀ R : ℝ≥0,
        reportedLikelihood T k p M q R ≤ reportedLikelihood T k p M q Rtilde)) := by
  refine ⟨likelihood_eq_poisson_prod T k p N,
    likelihood_le_at_rhat T k p N hExposure, ?_, ?_⟩
  · intro hp1
    have hexp : ∀ t ∈ Finset.Icc 1 T,
        ((renewalExposure k p N t : ℝ≥0) : ℝ) = ((N (t - 1) : ℕ) : ℝ) := by
      intro t ht
      have h := exposure_eq_pred_of_p1 T k p N hp hp1 t ht
      rw [h]
      exact NNReal.coe_natCast _
    have hden : (∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ))
        = ∑ t ∈ Finset.Icc 1 T, ((N (t - 1) : ℕ) : ℝ) := Finset.sum_congr rfl hexp
    have hRhat := rhat_coe T k p N
    rw [hRhat, hden]
    congr 1
    rw [Nat.cast_sum]
  · intro M q hq hM
    have hdiv : ∀ s ≤ T, M s / q s = ((N s : ℕ) : ℝ) := by
      intro s hs
      have hqs : q s ≠ 0 := ne_of_gt (hq s hs)
      rw [hM s hs, div_eq_iff hqs, mul_comm]
    have hexp : ∀ t ∈ Finset.Icc 1 T, reportedExposure k p M q t
        = ((renewalExposure k p N t : ℝ≥0) : ℝ) := by
      intro t ht
      simp only [reportedExposure, renewalExposure, NNReal.coe_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have htj : t - j ≤ T := le_trans (Nat.sub_le _ _) (Finset.mem_Icc.mp ht).2
      have hd : M (t - j) / q (t - j) = ((N (t - j) : ℕ) : ℝ) := hdiv _ htj
      rw [hd, NNReal.coe_mul, NNReal.coe_natCast]
    have hsum : (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t)
        = ∑ t ∈ Finset.Icc 1 T, ((renewalExposure k p N t : ℝ≥0) : ℝ) :=
      Finset.sum_congr rfl hexp
    have hpos : (0 : ℝ) < ∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t := by
      rw [hsum]
      exact exposure_sum_pos T k p N hExposure
    have hnum : (∑ t ∈ Finset.Icc 1 T, M t / q t)
        = ((∑ t ∈ Finset.Icc 1 T, N t : ℕ) : ℝ) := by
      have e1 : (∑ t ∈ Finset.Icc 1 T, M t / q t)
          = ∑ t ∈ Finset.Icc 1 T, ((N t : ℕ) : ℝ) :=
        Finset.sum_congr rfl (fun t ht => hdiv t (Finset.mem_Icc.mp ht).2)
      rw [e1, ← Nat.cast_sum]
    have hRtilde : (∑ t ∈ Finset.Icc 1 T, M t / q t)
          / (∑ t ∈ Finset.Icc 1 T, reportedExposure k p M q t)
        = ((((∑ t ∈ Finset.Icc 1 T, (N t : ℝ≥0))
          / (∑ t ∈ Finset.Icc 1 T, renewalExposure k p N t) : ℝ≥0)) : ℝ) := by
      have hRhat := rhat_coe T k p N
      rw [hnum, hsum, ← hRhat]
    have hrep : ∀ S : ℝ≥0,
        reportedLikelihood T k p M q (S : ℝ) = renewalLikelihood T k p N S := by
      intro S
      rw [likelihood_eq_poisson_prod]
      simp only [reportedLikelihood]
      refine Finset.prod_congr rfl fun t ht => ?_
      have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
      have hdivt : M t / q t = ((N t : ℕ) : ℝ) := hdiv t htT
      have hfloor : ⌊M t / q t⌋₊ = N t := by
        rw [hdivt]
        exact Nat.floor_natCast _
      have hrept : reportedExposure k p M q t
          = ((renewalExposure k p N t : ℝ≥0) : ℝ) := hexp t ht
      rw [hfloor, hdivt, hrept]
      simp only [← NNReal.coe_mul, Real.rpow_natCast]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨hdiv t ht, ?_⟩
      rw [hdiv t ht]
      exact Nat.floor_natCast _
    · exact hexp
    · exact hpos
    · apply div_nonneg
      · rw [hnum]
        positivity
      · exact le_of_lt hpos
    · exact hRtilde
    · exact hrep
    · intro R
      rw [hRtilde, hrep, hrep]
      exact likelihood_le_at_rhat T k p N hExposure R

end WantedExt.Biology.ThinnedPoissonRenewalWanted
