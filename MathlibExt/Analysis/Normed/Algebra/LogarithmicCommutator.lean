/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithms of exponential products near the identity

The strict derivative of the Mercator series at the identity is the identity. Taking the
difference between the two orders of an exponential product therefore detects the bracket
without any global assertion about the Baker–Campbell–Hausdorff series.
-/

@[expose] public section

open Filter Topology Asymptotics NormedSpace
namespace NormedSpace

open scoped ENNReal NNReal

private lemma logRadius {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] :
    0 < (logSeries ℝ A).radius := by
  apply lt_of_lt_of_le (show (0 : ℝ≥0∞) < (1 : ℝ≥0) by norm_num)
  apply (logSeries ℝ A).le_radius_of_eventually_le 1
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [NNReal.coe_one, one_pow, mul_one, logSeries_eq_ofScalars]
  refine (FormalMultilinearSeries.ofScalars_norm_le A _ n hn).trans ?_
  simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
  exact (div_le_one (by positivity)).2 (by exact_mod_cast hn)

private lemma strictLog {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : HasStrictFDerivAt (log : A → A) (1 : A →L[ℝ] A) 1 := by
  have hp := ((logSeries ℝ A).hasFPowerSeriesOnBall logRadius).hasFPowerSeriesAt.hasStrictFDerivAt
  have hd : HasStrictFDerivAt (logSeries ℝ A).sum (1 : A →L[ℝ] A) 0 := by
    convert! hp
    ext x
    change x = logSeries ℝ A 1 fun _ => x
    simp [logSeries_apply_eq]
  have ht := (hasStrictFDerivAt_id (𝕜 := ℝ) (1 : A)).sub_const (1 : A)
  rw [log_eq_logSeries_sum ℝ]
  have hd' : HasStrictFDerivAt (logSeries ℝ A).sum (1 : A →L[ℝ] A)
      ((fun x : A => id x - 1) 1) := by simpa using hd
  simpa [Function.comp_def] using hd'.comp (f := fun x : A => id x - 1) 1 ht

/-- The Mercator series converges to the algebra logarithm throughout a neighborhood of one.
Hypothesis: The ambient algebra is a complete real normed algebra.
Sources: Derived here from the defining logarithm power series. -/
theorem eventually_hasSum_logSeries {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : ∀ᶠ x : A in 𝓝 1,
    HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • (x - 1) ^ n) (log x) := by
  have ht : Tendsto (fun x : A => x - 1) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (1 : A))).sub_const (1 : A)
  filter_upwards [ht (Metric.eball_mem_nhds (0 : A) (logRadius (A := A)))] with x hx
  simpa [log_eq_logSeries_sum ℝ, logSeries_apply_eq] using
    ((logSeries ℝ A).hasFPowerSeriesOnBall logRadius).hasSum hx

private lemma logSwap {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {ι : Type*} {l : Filter ι} {u v : ι → A} {s : ι → ℝ} {b : A}
    (hu : Tendsto u l (𝓝 1)) (hv : Tendsto v l (𝓝 1)) (hs : ∀ᶠ i in l, s i ≠ 0)
    (hb : Tendsto (fun i => (s i)⁻¹ • (u i - v i)) l (𝓝 b)) :
    Tendsto (fun i => (s i)⁻¹ • (log (u i) - log (v i))) l (𝓝 b) := by
  have hO : (fun i => u i - v i) =O[l] s := by
    apply (isBigO_iff_isBoundedUnder_le_div hs).2
    simpa [norm_smul, norm_inv, div_eq_inv_mul] using hb.norm.isBoundedUnder_le
  have he : (fun i => log (u i) - log (v i) - (u i - v i)) =o[l] s :=
    ((strictLog (A := A)).isLittleO.comp_tendsto (hu.prodMk_nhds hv)).trans_isBigO hO
  simpa [smul_sub] using he.tendsto_inv_smul_nhds_zero.add hb

private lemma expSlope {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a : A) : Tendsto (fun t : ℝ => t⁻¹ • (exp (t • a) - 1))
    (𝓝[>] 0) (𝓝 a) := by
  simpa using (hasDerivAt_exp_smul_const a (0 : ℝ)).tendsto_slope_zero_right

private lemma expProdDeriv {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a b : A) :
    HasDerivAt (fun t : ℝ => exp (t • a) * exp (t • b))
    (a + b) 0 := by
  simpa [Pi.mul_def] using
    (hasDerivAt_exp_smul_const a (0 : ℝ)).mul (hasDerivAt_exp_smul_const b (0 : ℝ))

private lemma expCommSlope {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a b : A) : Tendsto
    (fun t : ℝ => (t ^ 2)⁻¹ •
      (exp (t • a) * exp (t • b) - exp (t • b) * exp (t • a))) (𝓝[>] 0) (𝓝 (a * b - b * a)) := by
  apply ((expSlope a).mul (expSlope b) |>.sub ((expSlope b).mul (expSlope a))).congr'
  filter_upwards with t
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub, pow_two, mul_inv_rev]
  congr 1
  noncomm_ring

/-- The first-order logarithmic rate of the product of two exponential paths is their sum.
Hypothesis: The ambient algebra is a complete real normed algebra.
Hypothesis: The two generators are arbitrary; the time parameter approaches zero from above.
Sources: J. G. Sumner, “Multiplicatively closed Markov models must form Lie algebras”,
ANZIAM J. 59 (2017), 240–246, Theorem 2.4.
First-order limit in the forward implication, generalized here. -/
theorem tendsto_inv_smul_log_exp_mul_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a b : A) :
    Tendsto (fun t : ℝ => t⁻¹ • log (exp (t • a) * exp (t • b))) (𝓝[>] 0) (𝓝 (a + b)) := by
  have hd := expProdDeriv a b
  have hlog := (strictLog (A := A)).hasFDerivAt
  have h' : HasFDerivAt log (1 : A →L[ℝ] A) ((fun t : ℝ => exp (t • a) * exp (t • b)) 0) := by
    simpa using hlog
  simpa using (h'.comp_hasDerivAt 0 hd).tendsto_slope_zero_right

/-- Reversing two exponential factors isolates the commutator at second order.
Hypothesis: The ambient algebra is a complete real normed algebra.
Hypothesis: Both generators are arbitrary and time approaches zero from above.
Sources: J. G. Sumner, “Multiplicatively closed Markov models must form Lie algebras”,
ANZIAM J. 59 (2017), 240–246, Theorem 2.4.
Antisymmetrized local limit derived here. -/
theorem tendsto_inv_sq_smul_log_exp_swap {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a b : A) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (log (exp (t • a) * exp (t • b)) -
      log (exp (t • b) * exp (t • a)))) (𝓝[>] 0) (𝓝 (a * b - b * a)) := by
  apply logSwap (s := fun t : ℝ => t ^ 2) _ _ _ (expCommSlope a b)
  · simpa using (expProdDeriv a b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using (expProdDeriv b a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using pow_ne_zero 2 ht.ne'

/-- On an idempotent direction, the Mercator series reduces to the real logarithm.
Hypothesis: The ambient algebra is a real normed algebra.
Hypothesis: The element `e` satisfies `e * e = e`.
Hypothesis: The real scalar `d` satisfies `|1 - d| < 1`.
Sources: Derived here from the real Mercator series, `Real.hasSum_pow_div_log_of_abs_lt_one`. -/
theorem hasSum_log_on_idempotent {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {e : A} (he : IsIdempotentElem e) {d : ℝ}
    (hd : |1 - d| < 1) :
    HasSum (fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • ((d - 1) • e) ^ n)
      (Real.log d • e) := by
  have h : HasSum (fun n : ℕ => (-((1-d)^(n+1) / (↑n + 1) : ℝ)) • e) (Real.log d • e) := by
    simpa using ((Real.hasSum_pow_div_log_of_abs_lt_one hd).neg.smul_const e)
  have hs : HasSum (fun n : ℕ => ((-1) ^ ((n + 1) + 1) / (n + 1 : ℕ) : ℝ) •
      ((d - 1) • e) ^ (n + 1)) (Real.log d • e) := by
    apply h.congr_fun (g := fun n : ℕ => ((-1) ^ ((n + 1) + 1) / (n + 1 : ℕ) : ℝ) •
      ((d - 1) • e) ^ (n + 1))
    · intro n
      rw [smul_pow, he.pow_succ_eq, smul_smul, show d - 1 = (-1) * (1 - d) by ring, mul_pow,
        pow_succ (-1 : ℝ) (n+1)]
      push_cast
      congr 1
      have hh : (-1 : ℝ) ^ (n+1) * (-1) ^ (n+1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (norm := ring) -( (1-d)^(n+1) / (n+1)) * hh
  simpa using (hasSum_nat_add_iff
    (f := fun n : ℕ => ((-1) ^ (n + 1) / n : ℝ) • ((d - 1) • e) ^ n) 1).mp hs

end NormedSpace
