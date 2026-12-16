/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# On-the-job search with a given wage distribution

Shimer's continuous-time economy in which employed and unemployed workers meet firms at the same
rate, for a given law of the wages met: the value `E w` of a worker employed at wage `w`, the
value `U` of an unemployed worker and the value `J w` of a job paying `w` to its firm.
`Domains.Economics.Labor.OnTheJobSearch.onTheJobSearchValues` constructs them for any probability
law of wages that gives no mass outside a bounded interval, any positive discount rate and any
nonnegative separation and contact rates, and proves that they satisfy the three value equations.
`WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues` is the wanted construction, derived
from it.

## Implementation notes

* The construction follows the source's closed form: `E w - U` is the integral from `z` to `w` of
  `1 / (r + s + λ (1 - F t))`, `U` then solves the unemployed worker's equation, and `J` solves
  the firm's.
* The employed worker's equation is proved for every real wage. Between two wages `a ≤ b`, the
  expected gain `∫ max (E w' - E w) 0 dμ(w')` falls by the integral over `[a, b]` of
  `μ((t, ∞)) / (r + s + λ (1 - F t))`, by exchanging the integral over the wage law with the
  integral in `t` on that bounded interval.

## References

* [R. Shimer, *On-the-job search and strategic bargaining*][shimer2006onthejob]
-/

public section

namespace Domains.Economics.Labor.OnTheJobSearch

open MeasureTheory ProbabilityTheory Set Function

-- The rate `r + s + λ (1 - F t)`.
private noncomputable def rate (μ : Measure ℝ) (r s lam t : ℝ) : ℝ :=
  r + s + lam * (1 - cdf μ t)

-- Its reciprocal, the derivative of `E` where `F` is continuous.
private noncomputable def invRate (μ : Measure ℝ) (r s lam t : ℝ) : ℝ :=
  1 / rate μ r s lam t

-- The gap `E w - U`, the integral of `invRate` from `z` to `w`.
private noncomputable def gap (μ : Measure ℝ) (r s lam z w : ℝ) : ℝ :=
  ∫ t in z..w, invRate μ r s lam t

-- `invRate t` when `t < w`, else `0`.
private noncomputable def kernel (μ : Measure ℝ) (r s lam t w : ℝ) : ℝ :=
  if t < w then invRate μ r s lam t else 0

-- The firm's rate `r + s + λ (1 - F(w⁻))`.
private noncomputable def rateLeft (μ : Measure ℝ) (r s lam w : ℝ) : ℝ :=
  r + s + lam * (1 - leftLim (cdf μ) w)

-- The unemployed worker's value.
private noncomputable def uValue (μ : Measure ℝ) (r s lam z : ℝ) : ℝ :=
  (z + lam * ∫ w', max (gap μ r s lam z w') 0 ∂μ) / r

-- The employed worker's value.
private noncomputable def eValue (μ : Measure ℝ) (r s lam z w : ℝ) : ℝ :=
  uValue μ r s lam z + gap μ r s lam z w

-- The firm's value of a job.
private noncomputable def jValue (μ : Measure ℝ) (r s lam x w : ℝ) : ℝ :=
  (x - w) / rateLeft μ r s lam w

private theorem r_le_rate {μ : Measure ℝ} {r s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 ≤ lam) (t : ℝ) :
    r ≤ rate μ r s lam t := by
  have h1 := cdf_le_one μ t
  have : 0 ≤ lam * (1 - cdf μ t) := mul_nonneg hlam (by linarith)
  unfold rate
  linarith

private theorem rate_pos {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam)
    (t : ℝ) : 0 < rate μ r s lam t :=
  hr.trans_le (r_le_rate hs hlam t)

private theorem invRate_pos {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (t : ℝ) : 0 < invRate μ r s lam t :=
  one_div_pos.mpr (rate_pos hr hs hlam t)

private theorem invRate_le {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (t : ℝ) : invRate μ r s lam t ≤ 1 / r :=
  one_div_le_one_div_of_le hr (r_le_rate hs hlam t)

private theorem invRate_monotone {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) : Monotone (invRate μ r s lam) := by
  intro t u htu
  refine one_div_le_one_div_of_le (rate_pos hr hs hlam u) ?_
  have h := (cdf μ).mono htu
  unfold rate
  nlinarith

private theorem intervalIntegrable_invRate {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) (a b : ℝ) :
    IntervalIntegrable (invRate μ r s lam) volume a b :=
  (invRate_monotone hr hs hlam).intervalIntegrable

private theorem continuous_gap {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (z : ℝ) : Continuous (gap μ r s lam z) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_invRate hr hs hlam) z

private theorem gap_sub {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam)
    (z a b : ℝ) : gap μ r s lam z a - gap μ r s lam z b = ∫ t in b..a, invRate μ r s lam t :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_invRate hr hs hlam z a)
    (intervalIntegrable_invRate hr hs hlam z b)

private theorem gap_self (μ : Measure ℝ) (r s lam z : ℝ) : gap μ r s lam z z = 0 :=
  intervalIntegral.integral_same

private theorem integral_invRate_nonneg {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) {a b : ℝ} (h : a ≤ b) : 0 ≤ ∫ t in a..b, invRate μ r s lam t :=
  intervalIntegral.integral_nonneg h fun t _ => (invRate_pos hr hs hlam t).le

private theorem integral_invRate_nonpos {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) {a b : ℝ} (h : b ≤ a) : ∫ t in a..b, invRate μ r s lam t ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  exact neg_nonpos.mpr (integral_invRate_nonneg hr hs hlam h)

private theorem strictMono_gap {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (z : ℝ) : StrictMono (gap μ r s lam z) := by
  intro a b hab
  rw [← sub_pos, gap_sub hr hs hlam]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_invRate hr hs hlam a b)
    (fun t _ => invRate_pos hr hs hlam t) hab

-- Between `a ≤ b`, the gain from a wage `w` falls by the integral of `kernel · w` over `[a, b]`.
private theorem gain_sub_pointwise {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (z : ℝ) {a b : ℝ} (hab : a ≤ b) (w : ℝ) :
    max (gap μ r s lam z w - gap μ r s lam z a) 0 -
        max (gap μ r s lam z w - gap μ r s lam z b) 0 =
      ∫ t in a..b, kernel μ r s lam t w := by
  rw [gap_sub hr hs hlam, gap_sub hr hs hlam]
  rcases le_or_gt w a with hwa | haw
  · rw [max_eq_right (integral_invRate_nonpos hr hs hlam hwa),
      max_eq_right (integral_invRate_nonpos hr hs hlam (hwa.trans hab)), sub_self]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le hab] at ht
    simp [kernel, not_lt.mpr (hwa.trans ht.1)]
  rcases le_or_gt w b with hwb | hbw
  · rw [max_eq_left (integral_invRate_nonneg hr hs hlam haw.le),
      max_eq_right (integral_invRate_nonpos hr hs hlam hwb), sub_zero]
    have hki : ∀ x y : ℝ, IntervalIntegrable (fun t => kernel μ r s lam t w) volume x y := by
      intro x y
      have hind : (fun t => kernel μ r s lam t w) = (Iio w).indicator (invRate μ r s lam) := by
        funext t
        simp [kernel, Set.indicator_apply, mem_Iio]
      rw [hind]
      exact ⟨(intervalIntegrable_invRate hr hs hlam x y).1.indicator measurableSet_Iio,
        (intervalIntegrable_invRate hr hs hlam x y).2.indicator measurableSet_Iio⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hki a w) (hki w b)]
    have h0 : ∫ t in w..b, kernel μ r s lam t w = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro t ht
      rw [uIcc_of_le hwb] at ht
      simp [kernel, not_lt.mpr ht.1]
    rw [h0, add_zero, intervalIntegral.integral_of_le haw.le,
      intervalIntegral.integral_of_le haw.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [kernel, ht.2]
  · rw [max_eq_left (integral_invRate_nonneg hr hs hlam haw.le),
      max_eq_left (integral_invRate_nonneg hr hs hlam hbw.le)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_invRate (μ := μ) hr hs hlam a b)
      (intervalIntegrable_invRate hr hs hlam b w)
    have hcongr : ∫ t in a..b, kernel μ r s lam t w = ∫ t in a..b, invRate μ r s lam t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hab] at ht
      simp [kernel, ht.2.trans_lt hbw]
    rw [hcongr]
    linarith

private theorem integrable_uncurry_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam) (a b : ℝ) :
    Integrable (uncurry (kernel μ r s lam)) ((volume.restrict (uIoc a b)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp [uIoc, Real.volume_Ioc])
  have hm : Measurable (uncurry (kernel μ r s lam)) := by
    change Measurable fun p : ℝ × ℝ => if p.1 < p.2 then invRate μ r s lam p.1 else 0
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((invRate_monotone hr hs hlam).measurable.comp measurable_fst) measurable_const
  refine (integrable_const (1 / r)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖kernel μ r s lam p.1 p.2‖ ≤ 1 / r
  unfold kernel
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_pos (invRate_pos hr hs hlam _)]
    exact invRate_le hr hs hlam _
  · simpa using (one_div_pos.mpr hr).le

private theorem integral_kernel {μ : Measure ℝ} {r s lam : ℝ} (t : ℝ) :
    ∫ w, kernel μ r s lam t w ∂μ = invRate μ r s lam t * μ.real (Ioi t) := by
  have h : kernel μ r s lam t = (Ioi t).indicator (fun _ => invRate μ r s lam t) := by
    funext w
    simp [kernel, Set.indicator_apply, mem_Ioi]
  rw [h, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]

private theorem intervalIntegrable_invRate_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam) (a b : ℝ) :
    IntervalIntegrable (fun t => invRate μ r s lam t * μ.real (Ioi t)) volume a b := by
  rw [intervalIntegrable_iff]
  have h := (integrable_uncurry_kernel (μ := μ) hr hs hlam a b).integral_prod_left
  simp only [uncurry_apply_pair, integral_kernel] at h
  exact h

private theorem integral_invRate_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam) (a b : ℝ) :
    ∫ t in a..b, invRate μ r s lam t * μ.real (Ioi t) =
      ∫ w, (∫ t in a..b, kernel μ r s lam t w) ∂μ := by
  rw [← intervalIntegral_integral_swap (integrable_uncurry_kernel hr hs hlam a b)]
  simp only [integral_kernel]

private theorem integrable_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ] {wMin wMax : ℝ}
    (hSupport : μ (Icc wMin wMax)ᶜ = 0) {h : ℝ → ℝ} (hc : Continuous h) : Integrable h μ := by
  have hres : μ.restrict (Icc wMin wMax) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hSupport)
  rw [← hres]
  exact hc.continuousOn.integrableOn_compact isCompact_Icc

-- The fall in the expected gain between `a ≤ b`.
private theorem gain_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) {wMin wMax : ℝ} (hSupport : μ (Icc wMin wMax)ᶜ = 0) (z : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ w, max (gap μ r s lam z w - gap μ r s lam z a) 0 ∂μ) -
        ∫ w, max (gap μ r s lam z w - gap μ r s lam z b) 0 ∂μ =
      ∫ t in a..b, invRate μ r s lam t * μ.real (Ioi t) := by
  have hc : ∀ c, Continuous fun w => max (gap μ r s lam z w - gap μ r s lam z c) 0 := fun c =>
    ((continuous_gap hr hs hlam z).sub continuous_const).max continuous_const
  rw [← integral_sub (integrable_of_continuous hSupport (hc a))
    (integrable_of_continuous hSupport (hc b)), integral_invRate_mul hr hs hlam a b]
  congr 1
  funext w
  exact gain_sub_pointwise hr hs hlam z hab w

-- The same, from `z` to any `w`.
private theorem gain_sub' {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) {wMin wMax : ℝ} (hSupport : μ (Icc wMin wMax)ᶜ = 0)
    (z w : ℝ) :
    (∫ w', max (gap μ r s lam z w') 0 ∂μ) -
        ∫ w', max (gap μ r s lam z w' - gap μ r s lam z w) 0 ∂μ =
      ∫ t in z..w, invRate μ r s lam t * μ.real (Ioi t) := by
  have key : (∫ w', max (gap μ r s lam z w' - gap μ r s lam z z) 0 ∂μ) -
      ∫ w', max (gap μ r s lam z w' - gap μ r s lam z w) 0 ∂μ =
        ∫ t in z..w, invRate μ r s lam t * μ.real (Ioi t) := by
    rcases le_total z w with h | h
    · exact gain_sub hr hs hlam hSupport z h
    · rw [intervalIntegral.integral_symm, ← gain_sub hr hs hlam hSupport z h]
      ring
  simpa only [gap_self, sub_zero] using key

private theorem rate_identity {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hlam : 0 ≤ lam) (t : ℝ) :
    (r + s) * invRate μ r s lam t + lam * (invRate μ r s lam t * μ.real (Ioi t)) = 1 := by
  have hI : μ.real (Ioi t) = 1 - cdf μ t := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have hd := rate_pos (μ := μ) hr hs hlam t
  rw [hI]
  unfold invRate
  unfold rate at hd ⊢
  field_simp

private theorem rates_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam) (z w : ℝ) :
    (r + s) * gap μ r s lam z w + lam * ∫ t in z..w, invRate μ r s lam t * μ.real (Ioi t) =
      w - z := by
  unfold gap
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((intervalIntegrable_invRate hr hs hlam z w).const_mul _)
      ((intervalIntegrable_invRate_mul hr hs hlam z w).const_mul _)]
  simp only [rate_identity hr hs hlam]
  simp

private theorem leftLim_cdf_nonneg (μ : Measure ℝ) (w : ℝ) : 0 ≤ leftLim (cdf μ) w :=
  (cdf_nonneg μ (w - 1)).trans ((cdf μ).mono.le_leftLim (by linarith))

private theorem leftLim_cdf_le_one (μ : Measure ℝ) (w : ℝ) : leftLim (cdf μ) w ≤ 1 :=
  ((cdf μ).mono.leftLim_le le_rfl).trans (cdf_le_one μ w)

private theorem leftLim_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    leftLim (cdf μ) w = μ.real (Iio w) := by
  have h := (cdf μ).measure_Iio (tendsto_cdf_atBot μ) w
  rw [measure_cdf, sub_zero] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (leftLim_cdf_nonneg μ w)]

private theorem rateLeft_pos {μ : Measure ℝ} {r s lam : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (w : ℝ) : 0 < rateLeft μ r s lam w := by
  have h1 := leftLim_cdf_le_one μ w
  have : 0 ≤ lam * (1 - leftLim (cdf μ) w) := mul_nonneg hlam (by linarith)
  unfold rateLeft
  linarith

private theorem integrable_jValue {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s lam : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) (hlam : 0 ≤ lam) {wMin wMax : ℝ}
    (hSupport : μ (Icc wMin wMax)ᶜ = 0) (x : ℝ) : Integrable (jValue μ r s lam x) μ := by
  have hres : μ.restrict (Icc wMin wMax) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hSupport)
  have hmono : Monotone fun w => 1 / rateLeft μ r s lam w := by
    intro a b hab
    refine one_div_le_one_div_of_le (rateLeft_pos hr hs hlam b) ?_
    have h := (cdf μ).mono.leftLim hab
    unfold rateLeft
    nlinarith
  have h1 : IntegrableOn (fun w => 1 / rateLeft μ r s lam w) (Icc wMin wMax) μ :=
    (hmono.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have h2 : IntegrableOn (fun w => 1 / rateLeft μ r s lam w * (x - w)) (Icc wMin wMax) μ :=
    h1.mul_continuousOn (continuous_const.sub continuous_id).continuousOn isCompact_Icc
  have hJ : jValue μ r s lam x = fun w => 1 / rateLeft μ r s lam w * (x - w) := by
    funext w
    unfold jValue
    ring
  rw [IntegrableOn, hres] at h2
  rw [hJ]
  exact h2

/-- **On-the-job search values for a given wage law.**
Workers and firms are risk neutral, live forever in continuous time and discount at rate $r > 0$.
A job produces $x$ and pays its wage $w$, and an unemployed worker gets $z$, for any real $x$ and
$z$. A job ends at rate $s \ge 0$, and every worker, employed or not, meets a firm at rate
$\lambda \ge 0$. The wage of the firm met follows a probability law $\mu$ on $\mathbb R$ that
gives no mass outside $[w_{\min}, w_{\max}]$, and a worker moves to that firm whenever its wage is
at least the worker's current wage. Let $F(w) = \mu((-\infty, w])$ be the law's distribution
function and $F(w^-) = \mu((-\infty, w))$ its left limit, and let
$$\Delta(w) = \int_z^w \frac{dt}{r + s + \lambda (1 - F(t))}$$
for every real $w$, an oriented integral that is negative for $w < z$; the rate in it is at
least $r$. The construction gives the value of an unemployed worker,
$$U = \frac{1}{r} \Bigl(z + \lambda \int \max(\Delta(w'), 0) \, d\mu(w')\Bigr),$$
the value $E(w) = U + \Delta(w)$ of a worker employed at wage $w$, and the value
$J(w) = (x - w) / (r + s + \lambda (1 - F(w^-)))$ of a job paying $w$ to its firm. It proves that
$E$ is strictly increasing on $[w_{\min}, w_{\max}]$; that $E$, $J$,
$w' \mapsto \max(E(w') - U, 0)$ and, for each $w \in [w_{\min}, w_{\max}]$,
$w' \mapsto \max(E(w') - E(w), 0)$ are $\mu$-integrable; that $F(w^-) = \mu((-\infty, w))$ for
every real $w$; and that, for every $w \in [w_{\min}, w_{\max}]$, with integrals over the whole
law, atoms included,
$$r E(w) = w + s (U - E(w)) + \lambda \int \max(E(w') - E(w), 0) \, d\mu(w'),$$
$$r U = z + \lambda \int \max(E(w') - U, 0) \, d\mu(w'),$$
$$r J(w) = x - w - (s + \lambda (1 - F(w^-))) J(w).$$

Source: [R. Shimer, *On-the-job search and strategic bargaining* (§2.1, pp. 814–815, equations
(1)–(4))][shimer2006onthejob], stated there for $s, \lambda > 0$ and $z < x$, with the wage law of
a measure of firms each paying its own wage, and with (3) obtained from (1) and (2) by
differentiating (1) where $F$ is continuous; any $s, \lambda \ge 0$ and real $x$ and $z$, any
probability law on $[w_{\min}, w_{\max}]$, the definitions of $E$ by (3) for every law, of $U$ by
(2) and of $J$ by (4), and the proofs of (1), (2), (4) and of the strict increase of $E$ are
derived here. -/
noncomputable def onTheJobSearchValues (r s lam x z wMin wMax : ℝ) (hr : 0 < r) (hs : 0 ≤ s)
    (hlam : 0 ≤ lam) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hSupport : μ (Icc wMin wMax)ᶜ = 0) :
    Σ E : ℝ → ℝ, Σ U : ℝ, {J : ℝ → ℝ //
      Integrable E μ ∧ Integrable J μ ∧
      StrictMonoOn E (Icc wMin wMax) ∧
      (∀ w ∈ Icc wMin wMax, Integrable (fun w' => max (E w' - E w) 0) μ) ∧
      Integrable (fun w' => max (E w' - U) 0) μ ∧
      (∀ w : ℝ, leftLim (cdf μ) w = μ.real (Iio w)) ∧
      (∀ w ∈ Icc wMin wMax,
        r * E w = w + s * (U - E w) + lam * ∫ w', max (E w' - E w) 0 ∂μ) ∧
      (r * U = z + lam * ∫ w', max (E w' - U) 0 ∂μ) ∧
      (∀ w ∈ Icc wMin wMax,
        r * J w = x - w - (s + lam * (1 - leftLim (cdf μ) w)) * J w)} :=
  ⟨eValue μ r s lam z, uValue μ r s lam z, jValue μ r s lam x, by
    have hE : Continuous (eValue μ r s lam z) :=
      continuous_const.add (continuous_gap hr hs hlam z)
    have hEE : ∀ w w', eValue μ r s lam z w' - eValue μ r s lam z w =
        gap μ r s lam z w' - gap μ r s lam z w := fun w w' => by
      unfold eValue
      ring
    have hEU : ∀ w', eValue μ r s lam z w' - uValue μ r s lam z = gap μ r s lam z w' :=
      fun w' => by
        unfold eValue
        ring
    have hU : r * uValue μ r s lam z = z + lam * ∫ w', max (gap μ r s lam z w') 0 ∂μ := by
      unfold uValue
      field_simp
    refine ⟨integrable_of_continuous hSupport hE, integrable_jValue hr hs hlam hSupport x,
      fun a _ b _ hab => ?_, fun w _ => integrable_of_continuous hSupport
        (((hE.sub continuous_const).max continuous_const)),
      integrable_of_continuous hSupport ((hE.sub continuous_const).max continuous_const),
      leftLim_cdf μ, fun w _ => ?_, ?_, fun w _ => ?_⟩
    · have := strictMono_gap (μ := μ) hr hs hlam z hab
      unfold eValue
      linarith
    · simp only [hEE w]
      have hkey := gain_sub' hr hs hlam hSupport z w
      have hsum := rates_integral (μ := μ) hr hs hlam z w
      unfold eValue
      linear_combination hU + hsum + lam * hkey
    · simp only [hEU]
      exact hU
    · have hd := rateLeft_pos (μ := μ) hr hs hlam w
      unfold jValue
      unfold rateLeft at hd ⊢
      field_simp
      ring⟩

end Domains.Economics.Labor.OnTheJobSearch

end

@[expose] public section

namespace WantedExt.Economics.OnTheJobSearchWanted

open MeasureTheory Set Function

-- Built from the general construction above, which needs none of `0 < v`, the wage law's form,
-- the measurability of `W`, `z < x` or `wMin ≤ wMax`, and only `0 ≤ s` and `0 ≤ λ`.
set_option linter.unusedVariables false in
/-- **On-the-job search with a given wage distribution.** For `v, r, s, λ > 0` and `z < x`, wanted
construction of employment values `E`, unemployment value `U`, and filled-job values `J` such that,
for every `w ∈ [wMin, wMax]`, `r E(w) = w + s (U - E(w)) + λ ∫ max (E(w') - E(w)) 0 dμ(w')` and `r
J(w) = x - w - (s + λ (1 - F(w⁻))) J(w)`, and `r U = z + λ ∫ max (E(w') - U) 0 dμ(w')`, where
`F(w⁻)` is `leftLim F w`. Workers have mass one; firms have Lebesgue mass `v` and wage schedule `W`.
The wage law `μ` is the pushforward of normalized Lebesgue measure on `[0, v]`, and `F` is its CDF.
Thus contacts sample firms uniformly, independently of their wage and employment size.

The equations describe continuous time, risk-neutral, infinitely lived workers and firms:
`r` is the discount rate, `s` the exogenous separation rate, `λ` the contact rate for both
employed and unemployed workers, `x` output per employee, and `z` unemployment flow income.
Strict increase of `E` on the wage interval makes higher wages better jobs. Workers switch
also at equal wages: their gain is zero, but the firm's departure rate uses `leftLim F w`,
identified explicitly with the fraction paying strictly less than `w`.

Measurability of `W`, bounds `wMin ≤ wMax` with `μ` concentrated on `[wMin, wMax]`, and
integrability of the value and gain functions make the distribution and expectations well-defined.
Integrability is required of the returned values. Integration over the full supported law preserves
endpoint atoms; no atomlessness or continuity of the wage distribution is assumed.

Source: R. Shimer, "On-the-job search and strategic bargaining", *European Economic Review*
50(4):811–830 (2006), Section 2.1, equations (1)–(2) and (4),
https://doi.org/10.1016/j.euroecorev.2006.01.008.
-/
@[nolint unusedArguments]
public noncomputable def onTheJobSearchValues
    (v r s lam x z wMin wMax : ℝ)
    (_hv : 0 < v) (_hr : 0 < r) (_hs : 0 < s) (_hContact : 0 < lam)
    (_hz : z < x) (_hBounds : wMin ≤ wMax)
    (W : ℝ → ℝ) (_hW : Measurable W)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_hWageLaw : μ = (ProbabilityTheory.cond volume (Icc 0 v)).map W)
    (_hSupport : μ (Icc wMin wMax)ᶜ = 0)
    (F : StieltjesFunction ℝ) (_hF : F = ProbabilityTheory.cdf μ) :
    Σ E : ℝ → ℝ, Σ U : ℝ, {J : ℝ → ℝ //
      Integrable E μ ∧ Integrable J μ ∧
      StrictMonoOn E (Icc wMin wMax) ∧
      (∀ w ∈ Icc wMin wMax, Integrable (fun w' => max (E w' - E w) 0) μ) ∧
      Integrable (fun w' => max (E w' - U) 0) μ ∧
      (∀ w : ℝ, leftLim F w = μ.real (Iio w)) ∧
      (∀ w ∈ Icc wMin wMax,
        r * E w = w + s * (U - E w) + lam * ∫ w', max (E w' - E w) 0 ∂μ) ∧
      (r * U = z + lam * ∫ w', max (E w' - U) 0 ∂μ) ∧
      (∀ w ∈ Icc wMin wMax,
        r * J w = x - w - (s + lam * (1 - leftLim F w)) * J w)} :=
  let G := Domains.Economics.Labor.OnTheJobSearch.onTheJobSearchValues r s lam x z wMin wMax _hr
    _hs.le _hContact.le μ _hSupport
  ⟨G.1, G.2.1, G.2.2.1, by
    subst _hF
    exact G.2.2.2⟩

end WantedExt.Economics.OnTheJobSearchWanted
