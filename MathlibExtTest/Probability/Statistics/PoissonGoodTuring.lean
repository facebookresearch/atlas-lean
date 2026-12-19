/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.Statistics.PoissonGoodTuring
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Poissonized Good–Turing risk under actual product laws -/

noncomputable section
open MeasureTheory ProbabilityTheory GoodTuring Filter Finset Topology
open scoped NNReal
namespace MathlibExtTest.Probability.GoodTuring

private def weight (n j : ℕ) : ℝ≥0 := if j < n + 1 then ((n : ℝ≥0) + 1)⁻¹ else 0
private abbrev C (j : ℕ) (ω : ℕ → ℕ) := ω j
private abbrev P (t : ℝ≥0) (n : ℕ) := Measure.infinitePi (fun j ↦ poissonMeasure (t * weight n j))
private lemma law (t : ℝ≥0) (n j : ℕ) : HasLaw (C j) (poissonMeasure (t * weight n j)) (P t n) :=
  (measurePreserving_eval_infinitePi (fun i ↦ poissonMeasure (t * weight n i)) j).hasLaw
private lemma ind (t : ℝ≥0) (n : ℕ) : iIndepFun C (P t n) :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
private lemma normalized (n : ℕ) : HasSum (fun j ↦ (weight n j : ℝ)) 1 := by
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (s := range (n + 1)) (f := fun j ↦ (weight n j : ℝ))
    (fun j hj ↦ by simp [weight, show ¬ j < n + 1 from fun h ↦ hj (mem_range.2 h)])
  convert h using 1
  simp [weight, apply_ite, Finset.sum_ite_of_true, ne_of_gt (by positivity : 0 < (n : ℝ) + 1)]
private abbrev K (s : ℕ) (ω : ℕ → ℕ) := ∑' j, if ω j = s then (1 : ℝ) else 0
private abbrev M (r n : ℕ) (ω : ℕ → ℕ) := ∑' j, if ω j = r then (weight n j : ℝ) else 0
private abbrev risk (t : ℝ≥0) (n : ℕ) := ∫ ω, (K 1 ω / t - M 0 n ω) ^ 2 ∂(P t n)

-- On n+1 equiprobable labels the missing-mass risk can be evaluated without a bound.
private lemma uniform_risk (t : ℝ≥0) (ht : 0 < t) (n : ℕ) :
    risk t n = (1 + (t : ℝ) / (n + 1)) * Real.exp (-((t : ℝ) / (n + 1))) / t := by
  rw [risk, poissonized_missing_mass_risk (normalized n) ht (law t n) (ind t n)]
  congr 1; rw [tsum_eq_sum (s := range (n + 1)) (fun j hj ↦ by
    simp [weight, show ¬ j < n + 1 from fun h ↦ hj (mem_range.2 h)])]
  rw [Finset.sum_congr rfl
      (g := fun _ ↦ ((n : ℝ) + 1)⁻¹ * (1 + t / (n + 1)) * Real.exp (-(t / (n + 1))))
    (fun j hj ↦ by simp [weight, mem_range.1 hj, div_eq_mul_inv])]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]; field_simp

-- This exhibits sharpness of 1/t over alphabets at fixed exposure, not relative consistency.
example (t : ℝ≥0) (ht : 0 < t) : Tendsto (risk t) atTop (𝓝 (1 / (t : ℝ))) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  simp only [mul_one_div, mul_zero] at h
  have H := (((tendsto_const_nhds (x := (1 : ℝ))).add h).mul
    ((Real.continuous_exp.tendsto _).comp h.neg)).div_const (t : ℝ)
  simp only [add_zero, neg_zero, Real.exp_zero, mul_one] at H
  exact H.congr fun n ↦ (uniform_risk t ht n).symm

-- One active label, mean sample size one, frequency one (not the missing mass):
-- the squared error has expectation 3/e, and the estimator uses doubletons rather than singletons.
example : (∫ ω, (2 * K 2 ω - M 1 0 ω) ^ 2 ∂(P 1 0)) = 3 * Real.exp (-1) := by
  have h := (poissonized_frequency_risk (normalized 0) one_pos (law 1 0) (ind 1 0) 1).2.2.1
  have hz (j : ℕ) : ∀ᵐ ω ∂(P 1 0), j ≠ 0 → ω j = 0 := by
    by_cases hj : j = 0
    · simp [hj]
    · have H := law 1 0 j; simp [weight, hj, poissonMeasure_zero] at H
      exact H.ae_eq_of_dirac.mono (fun ω hω _ ↦ hω)
  have hs (k : ℕ) : K (k + 1) =ᵐ[P 1 0] fun ω ↦ if ω 0 = k + 1 then (1 : ℝ) else 0 := by
    filter_upwards [ae_all_iff.2 hz] with ω hω; exact tsum_eq_single 0 fun j hj ↦ by simp [hω j hj]
  have hi' (k : ℕ) : Integrable (K (k + 1)) (P 1 0) := by
    apply Integrable.congr _ (hs k).symm
    exact (hit_memLp (law 1 0 0) (k + 1)).integrable (by simp)
  have he (k : ℕ) : (∫ ω, K (k + 1) ω ∂(P 1 0)) = (poissonMeasure 1).real {k + 1} := by
    rw [integral_congr_ae (hs k)]
    simpa [C, weight, hit] using hit_mean (law 1 0 0) (k + 1)
  change (∫ ω, (2 * K 2 ω - M 1 0 ω) ^ 2 ∂(P 1 0)) = _
  convert h.trans ?_ using 1
  · norm_num [K, M, Pi.sub_apply]
  · change (∫ ω, _ ∂(P 1 0)) = _
    norm_num only [Nat.cast_one, NNReal.coe_one, one_pow, div_one, Nat.reduceAdd] at *
    change (∫ ω, (2 : ℝ) * (2 * K 2 ω + 3 * K 3 ω) ∂(P 1 0)) = _
    rw [integral_const_mul, integral_add ((hi' 1).const_mul _) ((hi' 2).const_mul _),
      integral_const_mul, integral_const_mul, he 1, he 2, poissonMeasure_real_singleton,
      poissonMeasure_real_singleton]; norm_num [Nat.factorial]; ring

end MathlibExtTest.Probability.GoodTuring
