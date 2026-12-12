/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialMoments
public import MathlibExt.Probability.DeMoivreLaplace
public import MathlibExt.Probability.Statistics.DeltaMethod
import MathlibExt.Analysis.SpecialFunctions.Bernstein.Voronovskaya
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Delta variance of a contrast of log binomial proportions

Linearizing `∑ i, a i * log (X i / n i)` at the success probabilities gives a
coefficient `a i / (n i * p i)` on the count `X i`. Centering the linearization
only changes it by a constant. Independence lets its variance be computed exactly;
this is not an exact formula for the variance of the nonlinear statistic.
-/

@[expose] public section

open MeasureTheory
open scoped unitInterval

namespace ProbabilityTheory

/-- For independent real-valued binomial counts `X i` with sample sizes `n i > 0` and
success probabilities `0 < p i ≤ 1`, the variance of the linear term of the log contrast
with real coefficients `a i` is `∑ i, a i ^ 2 * (1 - p i) / (n i * p i)`.
The finite index type may be empty. The summands are written without centering since
subtracting their means leaves the variance unchanged.

Sources: McGurk et al., *American Journal of Human Genetics* 110 (2023),
supplemental methods §4.6, Eq. S9, <https://doi.org/10.1016/j.ajhg.2023.08.003>.
The finite weighted contrast is derived here. -/
theorem variance_binomial_log_contrast_linearization {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    {n : ι → ℕ} {p : ι → I} (a : ι → ℝ) (hn : ∀ i, 0 < n i)
    (hp : ∀ i, 0 < (p i : ℝ)) (hlaw : ∀ i, HasLaw (X i) Bin(ℝ, n i, p i) P)
    (hind : iIndepFun X P) :
    Var[∑ i, fun ω ↦ (a i / (n i * (p i : ℝ))) * X i ω; P] =
      ∑ i, a i ^ 2 * (1 - (p i : ℝ)) / (n i * (p i : ℝ)) := by
  let c := fun i ↦ a i / (n i * (p i : ℝ))
  have hmem (i : ι) : MemLp (X i) 2 P := (hlaw i).memLp <|
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (by simpa using integrable_map_cast_binomial (n := n i) (p := p i) (fun x : ℝ ↦ x ^ 2))
  have hind' := hind.comp (fun i (x : ℝ) ↦ c i * x) (fun i ↦ measurable_const.mul measurable_id)
  rw [IndepFun.variance_sum (fun i _ ↦ (hmem i).const_mul (c i))
    (fun _ _ _ _ hij ↦ hind'.indepFun hij)]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_const_mul, variance_of_hasLaw_binomial (hlaw i)]
  have hn' : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  dsimp only [c]
  field_simp [hn', (hp i).ne']

open Filter Topology

/-- For a success probability `p` and sample size `n`, the first-order standard error
of a log binomial proportion is `√(p(1-p)) / (p √n)`. Its statistical domain is
`0 < p < 1`, `n > 0`; the expression uses total real square root and division elsewhere.

Sources: McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
noncomputable def binomialLogSE (p : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (p * (1 - p)) / (p * Real.sqrt n)

/-- For `0 < p < 1` and `n > 0`, the squared log-scale binomial standard error is
`(1-p)/(n p)`.

Sources: McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem binomialLogSE_sq {p : ℝ} (hp : 0 < p) (h1 : p < 1) {n : ℕ} (hn : 0 < n) :
    binomialLogSE p n ^ 2 = (1 - p) / (n * p) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [binomialLogSE, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (mul_nonneg hp.le (sub_nonneg.mpr h1.le))]
  field_simp [hp.ne', hn']

/-- Let `X j` be independent Bernoulli indicators with common success probability
`0 < p < 1` on a probability space `P`. For the proportion `q` of successes in the
first `n` trials, `(log q - log p)/s` and `((1-q)/q)/((1-p)/p)` jointly converge in
law to `(Z,1)` as `n → ∞`, where `s = √(p(1-p))/(p √n)` and `Z` is standard normal.
We use `log 0 = 0` and totalized division for zero observed counts or sample size.

Sources: McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>; the joint limit is derived here. -/
theorem tendsto_binomial_log_and_variance_ratio {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p : I} (hp : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1)
    (X : ℕ → Ω → ℝ) (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) Ber(1, 0, p) P) :
    let q n ω := (∑ j ∈ Finset.range n, X j ω) / (n : ℝ)
    TendstoInDistribution (fun n ω ↦ ((Real.log (q n ω) - Real.log p) / binomialLogSE p n,
      ((1 - q n ω) / q n ω) / ((1 - (p : ℝ)) / p))) atTop (fun x : ℝ ↦ (x, (1 : ℝ)))
      (fun _ ↦ P) (gaussianReal 0 1) := by
  intro q
  let sd := Real.sqrt ((p : ℝ) * (1 - p))
  have hsd : 0 < sd := Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr h1))
  let r := fun n : ℕ ↦ Real.sqrt n / sd
  have hr : Tendsto r atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hsd
  have hm (n : ℕ) : AEMeasurable (q n) P :=
    (Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hX i).aemeasurable)).div_const _
  have hb (j : ℕ) : ∀ᵐ ω ∂P, X j ω = 0 ∨ X j ω = 1 := by
    apply ((hX j).ae_iff (p := fun t : ℝ ↦ t = 0 ∨ t = 1) (by measurability)).mpr
    rw [ae_iff]
    apply bernoulliMeasure_apply_of_notMem_of_notMem <;> simp
    measurability
  have hmean (j : ℕ) : P[X j] = (p : ℝ) := by
    rw [(hX j).integral_eq, integral_bernoulliMeasure]
    simp
  have hclt := deMoivreLaplace_tendstoInDistribution X hp h1 hb hmean hind
    (fun j ↦ (hX j).identDistrib (hX 0))
  have hnorm : TendstoInDistribution (fun n ω ↦ r n * (q n ω - p)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 1) := by
    refine hclt.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    by_cases hn : n = 0
    · subst n; simp [deMoivreLaplaceStandardized, r, q]
    have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [deMoivreLaplaceStandardized, mul_assoc (n : ℝ) (p : ℝ),
      Real.sqrt_mul hnr.le, r, q]
    change _ / (Real.sqrt n * sd) = _
    field_simp [hsd.ne', hnr.ne', (Real.sqrt_pos.mpr hnr).ne']
    rw [Real.sq_sqrt hnr.le, mul_comm]
  have hc : TendstoInMeasure P q atTop (fun _ ↦ (p : ℝ)) := hnorm.tendstoInMeasure_of_smul_sub hr
  have hd : HasDerivAt (fun x : ℝ ↦ (p : ℝ) * Real.log x) 1 p := by
    simpa [hp.ne'] using (Real.hasDerivAt_log hp.ne').const_mul (p : ℝ)
  have hl := hnorm.delta_method_real hr hd hm
    (fun n ↦ aemeasurable_const.mul (Real.measurable_log.comp_aemeasurable (hm n)))
  let v := fun t : ℝ ↦ ((1 - t) / t) / ((1 - (p : ℝ)) / p)
  have hv : ContinuousAt v (p : ℝ) := by dsimp [v]; fun_prop (disch := positivity)
  have hv1 : v p = 1 := div_self (div_pos (sub_pos.mpr h1) hp).ne'
  have hvr := hc.comp_const_of_continuousAt hv
  rw [hv1] at hvr
  have hj := hl.prodMk_of_tendstoInMeasure_const _ _ _ hvr
    (fun n ↦ (by dsimp [v]; fun_prop : Measurable v).comp_aemeasurable (hm n))
  refine hj.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · congr 1
    simp only [r, binomialLogSE, sd, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · simp

/-- With `X` a binomial count of `n > 0` trials of success probability `p ∈ [0,1]`,
the fourth central moment of the observed proportion `X/n` is at most `1/n²`.

Sources: G. G. Lorentz, *Bernstein Polynomials*, 2nd ed., Chapter 1;
`bernstein.fourth_moment_le` gives the bound for the Bernstein weights. -/
theorem integral_binomial_proportion_sub_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {p : I} {n : ℕ} (hn : 0 < n) (hX : HasLaw X Bin(n, p) P) :
    (∫ ω, ((X ω : ℝ) / n - p) ^ 4 ∂P) ≤ 1 / (n : ℝ) ^ 2 := by
  have h := hX.integral_comp (f := fun j : ℕ ↦ ((j : ℝ) / n - p) ^ 4) (by fun_prop)
  rw [show (fun ω ↦ ((X ω : ℝ) / n - p) ^ 4) =
    (fun j : ℕ ↦ ((j : ℝ) / n - p) ^ 4) ∘ X by rfl, h, integral_binomial,
    ← Nat.range_succ_eq_Iic, Finset.sum_range]
  convert! bernstein.fourth_moment_le hn.ne' p using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [bernstein_apply, bernstein.z, smul_eq_mul]
  ring

/-- For `p > 0` there is a positive constant `C`, independent of the sample size, such that
for `1 ≤ j ≤ n`, `q = j/n`, the first-order log remainder satisfies
`|log q - log p - (q-p)/p| ≤ C (1+log n) (q-p)²`.

Sources: derived here from `1 - 1/t ≤ log t ≤ t - 1` for `t > 0`;
McGurk et al., supplemental methods §4.6, Eq. S9,
<https://doi.org/10.1016/j.ajhg.2023.08.003>, motivates the binomial grid. -/
theorem exists_log_proportion_remainder_bound {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n j : ℕ}, 0 < j → j ≤ n →
      let q := (j : ℝ) / n
      |Real.log q - Real.log p - (q - p) / p| ≤ C * (1 + Real.log n) * (q - p) ^ 2 := by
  let C := 4 * (2 + |Real.log p|) / p ^ 2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n j hj hjn q
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hj.trans_le hjn
  have hn' : (0 : ℝ) < n := by linarith
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hq : 0 < q := div_pos (by positivity) hn'
  have hq1 : q ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hjn)
  have hln := Real.log_nonneg hn
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have hC : C * p ^ 2 = 4 * (2 + |Real.log p|) := div_mul_cancel₀ _ hp2.ne'
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hlog : |Real.log q| ≤ Real.log n := by
    rw [abs_of_nonpos (Real.log_nonpos hq.le hq1)]
    have hh := Real.log_le_log (inv_pos.mpr hn')
      (show (n : ℝ)⁻¹ ≤ q by dsimp [q]; rw [← one_div]; gcongr)
    rw [Real.log_inv] at hh
    linarith
  by_cases hnear : p / 2 ≤ q
  · let t := q / p
    have ht : 0 < t := div_pos hq hp
    have ht2 : 1 / 2 ≤ t := (le_div_iff₀ hp).mpr (by linarith)
    have hlin : (q - p) / p = t - 1 := by dsimp [t]; field_simp
    have htaylor : |Real.log t - (t - 1)| ≤ 2 * (t - 1) ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos ht)), neg_sub]
      calc t - 1 - Real.log t ≤ t - 1 - (1 - t⁻¹) := by
            linarith [Real.one_sub_inv_le_log_of_pos ht]
        _ = (t - 1) ^ 2 / t := by field_simp
        _ ≤ 2 * (t - 1) ^ 2 := by
          apply (div_le_iff₀ ht).mpr
          nlinarith [mul_nonneg (sq_nonneg (t - 1)) (sub_nonneg.mpr ht2)]
    rw [← Real.log_div hq.ne' hp.ne', hlin]
    refine htaylor.trans ?_
    rw [← hlin]
    calc 2 * ((q - p) / p) ^ 2 = (2 / p ^ 2) * (q - p) ^ 2 := by rw [div_pow]; ring
         _ ≤ _ := by
           have hcoeff : 2 / p ^ 2 ≤ C :=
             (div_le_iff₀ hp2).mpr (by nlinarith [abs_nonneg (Real.log p)])
           have := mul_nonneg hCpos.le hln
           gcongr
           linarith
  · have hd : p ^ 2 / 4 ≤ (q - p) ^ 2 := by nlinarith [sq_nonneg (q - p / 2),
        mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_ge hnear))]
    have hc : 2 + |Real.log p| ≤ C * (q - p) ^ 2 := by
      nlinarith [mul_nonneg hCpos.le (sub_nonneg.mpr hd)]
    have hl : |(q - p) / p| ≤ 1 := by
      rw [abs_le]
      exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩
    calc |Real.log q - Real.log p - (q - p) / p| ≤ |Real.log q| + |Real.log p| + |(q - p) / p| :=
          (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ (2 + |Real.log p|) * (1 + Real.log n) := by
          nlinarith [mul_nonneg (abs_nonneg (Real.log p)) hln]
      _ ≤ C * (1 + Real.log n) * (q - p) ^ 2 := by
          calc _ ≤ (C * (q - p) ^ 2) * (1 + Real.log n) := by gcongr
               _ = _ := by ring

/-- If `Lₖ` and `Rₖ` are square integrable on a probability space, `Var Lₖ = vₖ > 0`
and `E[Rₖ²]/vₖ → 0`, then `Var(Lₖ + Rₖ)/vₖ → 1`. No independence is assumed.

Sources: derived here by the covariance form of Cauchy–Schwarz and variance additivity
with the covariance term, for the delta approximation in McGurk et al., supplemental
methods §4.6, Eq. S9, <https://doi.org/10.1016/j.ajhg.2023.08.003>. -/
theorem tendsto_variance_ratio_of_mean_square_remainder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L R : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hL : ∀ k, MemLp (L k) 2 P) (hR : ∀ k, MemLp (R k) 2 P) (hv : ∀ k, 0 < v k)
    (hvar : ∀ k, Var[L k; P] = v k)
    (hsmall : Tendsto (fun k ↦ (∫ ω, R k ω ^ 2 ∂P) / v k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ Var[L k + R k; P] / v k) atTop (𝓝 1) := by
  have hr : Tendsto (fun k ↦ Var[R k; P] / v k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ div_nonneg (variance_nonneg ..) (hv k).le)
      (fun k ↦ div_le_div_of_nonneg_right (variance_le_expectation_sq (hR k).aestronglyMeasurable)
        (hv k).le) hsmall
  let b := fun k ↦ cov[L k, R k; P] / v k
  have hb (k) : b k ^ 2 ≤ Var[R k; P] / v k := by
    have hn := variance_nonneg ((fun ω ↦ b k * L k ω) - R k) P
    rw [variance_sub ((hL k).const_mul _) (hR k), variance_const_mul, covariance_const_mul_left,
      hvar] at hn
    have he : b k * v k = cov[L k, R k; P] := div_mul_cancel₀ _ (hv k).ne'
    apply (le_div_iff₀ (hv k)).mpr
    rw [← he] at hn
    nlinarith
  have hb2 := squeeze_zero (fun k ↦ sq_nonneg (b k)) hb hr
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hb2)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hb0.const_mul 2)).add hr
  simp only [mul_zero, add_zero] at h
  refine h.congr fun k ↦ ?_
  rw [variance_add (hL k) (hR k), hvar]
  dsimp [b]
  field_simp [(hv k).ne']

end ProbabilityTheory
