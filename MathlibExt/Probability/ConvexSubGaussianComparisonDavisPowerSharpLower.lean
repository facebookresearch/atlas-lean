/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSystemExistsUnique
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Davis–Power lower bound and extremal variable

The Davis–Power constant is defined from its equation system. The lower-bound argument
uses an exponential random variable to construct a radius with the capped Gaussian tail,
then selects signs at the Davis–Power threshold and compares a convex hinge with a Gaussian.
The same signed radius is an explicit witness against every smaller positive scale.

Source: Davis and Power, *The sharp one-dimensional convex sub-Gaussian comparison constant*,
<https://arxiv.org/abs/2604.03170v1>, Lemma 10 and the sharpness proof of Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ConvexSubGaussianComparison

namespace MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis


/-- **Values of $c_0$ solving the Davis–Power system.** Let $\varphi(t) = e^{-t^2/2}/\sqrt{2\pi}$
be the standard Gaussian density, $B = \frac12 \int_0^\infty \min(1, 2e^{-t^2/2})\,dt$ and
$h(x) = 2x e^{-x^2/2} + 2\int_x^\infty e^{-t^2/2}\,dt$. This is the set of reals $c_0$ for which
there are reals $a$, $p_0$, $z$ with $a > \sqrt{2 \log 2}$, $h(a) = B$, $p_0 = 2e^{-a^2/2}$,
$0 < p_0 < 1$, $\int_z^\infty \varphi(t)\,dt = p_0$ and $c_0 = B / \varphi(z)$. -/
noncomputable def davisPowerC0Values : Set ℝ :=
  {c | ∃ q : DavisPowerSolution, q.IsValid ∧ q.c0 = c}

/-- **The Davis–Power constant $c_0$.** Let $\varphi(t) = e^{-t^2/2}/\sqrt{2\pi}$ be the standard
Gaussian density, $B = \frac12 \int_0^\infty \min(1, 2e^{-t^2/2})\,dt$ and
$h(x) = 2x e^{-x^2/2} + 2\int_x^\infty e^{-t^2/2}\,dt$. The constant $c_0$ is the infimum of the
set of reals $c$ for which there are reals $a$, $p_0$, $z$ with $a > \sqrt{2 \log 2}$, $h(a) = B$,
$p_0 = 2e^{-a^2/2}$, $0 < p_0 < 1$, $\int_z^\infty \varphi(t)\,dt = p_0$ and $c = B / \varphi(z)$.
The infimum of a set of reals that is empty or unbounded below is taken to be $0$.

If the system has exactly one solution $(a, p_0, z, c)$, then $c_0 = c$. The constant is defined
from the equation system, not from numerical data. -/
noncomputable def davisPowerC0 : ℝ :=
  sInf davisPowerC0Values

end MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExt.Probability.ConvexSubGaussianComparisonWanted

open Set

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private noncomputable def radius (x : ℝ) : ℝ :=
  Real.sqrt (2 * (Real.log 2 + x))

private lemma radius_measurable : Measurable radius := by
  unfold radius
  fun_prop

private lemma radius_tail (t : ℝ) (ht : 0 ≤ t) :
    (expMeasure 1).real {x | t < radius x} = gaussianTailEnvelope t := by
  have hs : {x | t < radius x} = Ioi (t ^ 2 / 2 - Real.log 2) := by
    ext x
    simp only [mem_ofPred_eq, radius, Real.lt_sqrt ht, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hs]
  have hc := cdf_expMeasure_eq zero_lt_one (t ^ 2 / 2 - Real.log 2)
  rw [cdf_eq_real] at hc
  have hm : (expMeasure 1).real (Ioi (t ^ 2 / 2 - Real.log 2)) =
      1 - (expMeasure 1).real (Iic (t ^ 2 / 2 - Real.log 2)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    simp
  rw [hm, hc]
  simp only [one_mul]
  have he : Real.exp (-(t ^ 2 / 2 - Real.log 2)) =
      2 * Real.exp (-t ^ 2 / 2) := by
    rw [show -(t ^ 2 / 2 - Real.log 2) = Real.log 2 + (-t ^ 2 / 2) by ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  split_ifs with h
  · rw [he, gaussianTailEnvelope, min_eq_right]
    · ring
    · have hb := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
      simpa only [one_mul] using (he ▸ hb)
  · rw [gaussianTailEnvelope, min_eq_left]
    · ring
    · have hb := Real.one_le_exp_iff.mpr (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      simpa only [one_mul] using (he ▸ hb)

private lemma radius_integrable : Integrable radius (expMeasure 1) := by
  have hn : 0 ≤ᵐ[expMeasure 1] radius :=
    Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _
  apply (lintegral_ofReal_ne_top_iff_integrable radius_measurable.aestronglyMeasurable hn).mp
  rw [lintegral_eq_lintegral_meas_lt (expMeasure 1) hn radius_measurable.aemeasurable]
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have hf : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.exp (-(1 / 2) * t ^ 2))) < ⊤ :=
    hi.integrableOn.lintegral_lt_top
  apply ne_of_lt
  apply lt_of_le_of_lt _ hf
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  rw [← ofReal_measureReal, radius_tail t ht.le]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianTailEnvelope]
  have he : -t ^ 2 / 2 = -(1 / 2) * t ^ 2 := by ring
  rw [he]
  exact min_le_right _ _

private lemma radius_mean : ∫ x, radius x ∂expMeasure 1 = davisPowerA := by
  rw [radius_integrable.integral_eq_integral_meas_lt
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg _)]
  rw [davisPowerA, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => radius_tail t ht.le

private lemma radius_truncated (q : DavisPowerSolution) (hq : q.IsValid) :
    ∫ x, {x | q.a < radius x}.indicator radius x ∂expMeasure 1 = davisPowerB := by
  have ha : 0 ≤ q.a := (Real.sqrt_nonneg _).trans hq.1.le
  have hm : MeasurableSet {x | q.a < radius x} :=
    measurableSet_lt measurable_const radius_measurable
  have hi : Integrable (fun x => max (radius x - q.a) 0) (expMeasure 1) :=
    (radius_integrable.sub (integrable_const q.a)).pos_part
  have hp : ∫ x, max (radius x - q.a) 0 ∂expMeasure 1 =
      ∫ t in Ioi q.a, gaussianTailEnvelope t := by
    rw [hi.integral_eq_integral_meas_lt
      (Filter.Eventually.of_forall fun x => le_max_right _ _)]
    have hh : ∀ t ∈ Ioi (0 : ℝ),
        (expMeasure 1).real {x | t < max (radius x - q.a) 0} =
          gaussianTailEnvelope (t + q.a) := by
      intro t ht
      have ht : 0 < t := ht
      have hs : {x | t < max (radius x - q.a) 0} = {x | t + q.a < radius x} := by
        ext x
        simp only [mem_ofPred_eq, lt_max_iff]
        constructor
        · rintro (h | h)
          · linarith
          · exact (not_lt.mpr ht.le h).elim
        · intro h
          left
          linarith
      rw [hs, radius_tail _ (by linarith)]
    rw [setIntegral_congr_fun measurableSet_Ioi hh]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    convert integral_add_right_eq_self (μ := volume)
      ((Ioi q.a).indicator gaussianTailEnvelope) q.a using 1
    congr 1
    funext t
    by_cases ht : 0 < t
    · simp [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
        indicator_of_mem (show t + q.a ∈ Ioi q.a by change q.a < t + q.a; linarith)]
    · simp [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        indicator_of_notMem (show t + q.a ∉ Ioi q.a by
          change ¬q.a < t + q.a
          linarith)]
  have he : ∫ t in Ioi q.a, gaussianTailEnvelope t =
      2 * ∫ t in Ici q.a, Real.exp (-t ^ 2 / 2) := by
    rw [integral_Ici_eq_integral_Ioi, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht : q.a < t := ht
    have hb : 2 * Real.exp (-t ^ 2 / 2) ≤ q.p0 := by
      rw [hq.2.2.1]
      gcongr
    exact min_eq_right (hb.trans hq.2.2.2.2.1.le)
  have hid : (fun x => {x | q.a < radius x}.indicator radius x) =
      fun x => max (radius x - q.a) 0 +
        q.a * {x | q.a < radius x}.indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ {x | q.a < radius x}
    · have hxa : q.a < radius x := hx
      simp [indicator_of_mem hx, max_eq_left (by linarith : 0 ≤ radius x - q.a)]
    · have hxa : ¬q.a < radius x := hx
      simp [indicator_of_notMem hx, max_eq_right (by linarith : radius x - q.a ≤ 0)]
  rw [hid, integral_add hi ((integrable_const (1 : ℝ)).indicator hm |>.const_mul q.a),
    hp, he, integral_const_mul, integral_indicator hm, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have ht : gaussianTailEnvelope q.a = q.p0 := by
    rw [gaussianTailEnvelope, ← hq.2.2.1, min_eq_right hq.2.2.2.2.1.le]
  rw [radius_tail q.a ha, ht]
  have hb := hq.2.1
  unfold davisPowerH at hb
  rw [hq.2.2.1]
  linarith

private noncomputable def signedRadius (a x : ℝ) : ℝ :=
  2 * {x | a < radius x}.indicator radius x - radius x

private lemma signedRadius_abs (a x : ℝ) : |signedRadius a x| = radius x := by
  have hn : 0 ≤ radius x := Real.sqrt_nonneg _
  by_cases hx : x ∈ {x | a < radius x}
  · simp only [signedRadius, indicator_of_mem hx]
    rw [show 2 * radius x - radius x = radius x by ring, abs_of_nonneg hn]
  · simp [signedRadius, indicator_of_notMem hx, abs_of_nonneg hn]

private lemma signedRadius_saturates (a : ℝ) :
    SaturatesGaussianTail (expMeasure 1) (signedRadius a) := by
  intro t ht
  simp only [signedRadius_abs]
  rw [← ofReal_measureReal, radius_tail t ht]

private lemma signedRadius_subgaussian (q : DavisPowerSolution) (hq : q.IsValid) :
    IsOneSubGaussianTail (expMeasure 1) (signedRadius q.a) := by
  have hm : MeasurableSet {x | q.a < radius x} :=
    measurableSet_lt measurable_const radius_measurable
  have hi : Integrable (signedRadius q.a) (expMeasure 1) :=
    ((radius_integrable.indicator hm).const_mul 2).sub radius_integrable
  refine ⟨?_, hi, ?_, ?_⟩
  · exact ((radius_measurable.indicator hm).const_mul 2).sub radius_measurable
  · change ∫ x, 2 * {x | q.a < radius x}.indicator radius x - radius x ∂expMeasure 1 = 0
    rw [integral_sub ((radius_integrable.indicator hm).const_mul 2) radius_integrable,
      integral_const_mul, radius_truncated q hq, radius_mean, davisPowerB]
    ring
  · intro t ht
    rw [signedRadius_saturates q.a t ht]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

private lemma signedRadius_hinge_lower (q : DavisPowerSolution) (hq : q.IsValid) (t : ℝ) :
    davisPowerB - t * q.p0 ≤
      ∫ x, max (signedRadius q.a x - t) 0 ∂expMeasure 1 := by
  have ha : 0 ≤ q.a := (Real.sqrt_nonneg _).trans hq.1.le
  have hm : MeasurableSet {x | q.a < radius x} :=
    measurableSet_lt measurable_const radius_measurable
  have hi := ((signedRadius_subgaussian q hq).integrable.sub (integrable_const t)).pos_part
  have hl : ∫ x, {x | q.a < radius x}.indicator (fun x => radius x - t) x ∂expMeasure 1 =
      davisPowerB - t * q.p0 := by
    have hid : (fun x => {x | q.a < radius x}.indicator (fun x => radius x - t) x) =
        fun x => {x | q.a < radius x}.indicator radius x -
          {x | q.a < radius x}.indicator (fun _ => t) x := by
      funext x
      exact congrFun (indicator_sub _ _ _) x
    rw [hid, integral_sub (radius_integrable.indicator hm) ((integrable_const t).indicator hm),
      radius_truncated q hq, integral_indicator hm, setIntegral_const]
    have ht : gaussianTailEnvelope q.a = q.p0 := by
      rw [gaussianTailEnvelope, ← hq.2.2.1, min_eq_right hq.2.2.2.2.1.le]
    rw [radius_tail q.a ha, ht]
    simp [mul_comm]
  rw [← hl]
  apply integral_mono ((radius_integrable.sub (integrable_const t)).indicator hm) hi
  intro x
  change {x | q.a < radius x}.indicator (fun x => radius x - t) x ≤
    max (signedRadius q.a x - t) 0
  by_cases hx : x ∈ {x | q.a < radius x}
  · simp only [indicator_of_mem hx, signedRadius]
    exact le_max_of_le_left (by linarith)
  · rw [indicator_of_notMem hx]
    exact le_max_right _ _

private lemma gaussian_hinge_integral (c z : ℝ) (hc : 0 ≤ c) :
    ∫ g, max (c * g - c * z) 0 ∂gaussianReal 0 1 =
      c * gaussianPDFReal 0 1 z - c * z * standardNormalTail z := by
  have hp : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hi : Integrable (fun g => g * gaussianPDFReal 0 1 g) volume := by
    convert (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹ using 1
    funext g
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [show -g ^ 2 / 2 = -(1 / 2) * g ^ 2 by ring]
    ring
  have hd : ∀ g ∈ Ioi z,
      HasDerivAt (fun x => -gaussianPDFReal 0 1 x) (g * gaussianPDFReal 0 1 g) g := by
    intro g _
    have h := (((hasDerivAt_id g).pow 2).neg.div_const 2).exp.const_mul
      (-(Real.sqrt (2 * Real.pi))⁻¹)
    convert h using 1
    · funext x
      simp [gaussianPDFReal]
    · simp [gaussianPDFReal]
      ring
  have hl : Filter.Tendsto (fun x => -gaussianPDFReal 0 1 x) Filter.atTop (nhds 0) := by
    have he : Filter.Tendsto (fun x : ℝ => -x ^ 2 / 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atBot_div_const two_pos
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop two_ne_zero))
    have h := (Real.tendsto_exp_atBot.comp he).const_mul
      (-(Real.sqrt (2 * Real.pi))⁻¹)
    simpa [gaussianPDFReal] using h
  have hm : ∫ g in Ioi z, g * gaussianPDFReal 0 1 g = gaussianPDFReal 0 1 z := by
    have hcont : Continuous (fun x => -gaussianPDFReal 0 1 x) := by
      unfold gaussianPDFReal
      fun_prop
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hd hi.integrableOn hl]
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hs : (fun g => gaussianPDFReal 0 1 g • max (c * g - c * z) 0) =
      (Ioi z).indicator (fun g => c * (g * gaussianPDFReal 0 1 g) -
        c * z * gaussianPDFReal 0 1 g) := by
    funext g
    by_cases hg : g ∈ Ioi z
    · have hgz : z < g := hg
      rw [indicator_of_mem hg, max_eq_left (by nlinarith : 0 ≤ c * g - c * z),
        smul_eq_mul]
      ring
    · have hgz : g ≤ z := le_of_not_gt hg
      rw [indicator_of_notMem hg, max_eq_right (by nlinarith : c * g - c * z ≤ 0),
        smul_eq_mul, mul_zero]
  rw [hs, integral_indicator measurableSet_Ioi,
    integral_sub (hi.const_mul c).integrableOn (hp.const_mul (c * z)).integrableOn,
    integral_const_mul, integral_const_mul, hm, standardNormalTail,
    integral_Ici_eq_integral_Ioi]

-- This hinge at `c * z` is the same test for every positive comparison scale.
private lemma solution_c0_le_of_signedRadius_dominated (q : DavisPowerSolution) (hq : q.IsValid)
    {c : ℝ} (hc : 0 ≤ c)
    (hdom : ConvexDominated (expMeasure 1) (signedRadius q.a) (gaussianReal 0 1)
      (fun g : ℝ => c * g)) :
    q.c0 ≤ c := by
  have hf : ConvexOn ℝ univ (fun x : ℝ => max (x - c * q.z) 0) := by
    simpa only [Pi.sup_def, Pi.add_def, id_eq, sub_eq_add_neg] using
      ((convexOn_id convex_univ).add_const (-(c * q.z))).sup (convexOn_const 0 convex_univ)
  have hXi : Integrable (fun x => max (signedRadius q.a x - c * q.z) 0) (expMeasure 1) :=
    ((signedRadius_subgaussian q hq).integrable.sub (integrable_const (c * q.z))).pos_part
  have hGi : Integrable (fun g => max (c * g - c * q.z) 0) (gaussianReal 0 1) :=
    (((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).const_mul c
      |>.sub (integrable_const (c * q.z))).pos_part
  have hcomp := hdom (fun x => max (x - c * q.z) 0) hf hXi hGi
  change (∫ x, max (signedRadius q.a x - c * q.z) 0 ∂expMeasure 1) ≤
    ∫ g, max (c * g - c * q.z) 0 ∂gaussianReal 0 1 at hcomp
  rw [gaussian_hinge_integral c q.z hc, hq.2.2.2.2.2.1] at hcomp
  have hlower := signedRadius_hinge_lower q hq (c * q.z)
  have hbound : davisPowerB ≤ c * gaussianPDFReal 0 1 q.z := by linarith
  rw [hq.2.2.2.2.2.2]
  exact (div_le_iff₀ (gaussianPDFReal_pos 0 1 q.z one_ne_zero)).mpr hbound

private lemma davisPowerC0_bounds (q : DavisPowerSolution) (hq : q.IsValid) :
    0 ≤ davisPowerC0 ∧ davisPowerC0 ≤ q.c0 := by
  have hB : 0 ≤ davisPowerB := by
    rw [davisPowerB, ← radius_mean]
    exact div_nonneg (integral_nonneg fun x => Real.sqrt_nonneg _) (by norm_num)
  have hvalues : ∀ x ∈ davisPowerC0Values, 0 ≤ x := by
    rintro x ⟨r, hr, rfl⟩
    rw [hr.2.2.2.2.2.2]
    exact div_nonneg hB (gaussianPDFReal_nonneg 0 1 r.z)
  have hmember : q.c0 ∈ davisPowerC0Values := ⟨q, hq, rfl⟩
  exact ⟨le_csInf ⟨q.c0, hmember⟩ hvalues, csInf_le ⟨0, hvalues⟩ hmember⟩

/-- **Davis–Power lower bound for admissible variance factors.** Every admissible variance factor
$C \in [0, \infty]$ satisfies $c_0^2 \le C$, where $c_0$ is the Davis–Power constant. Here $C$ is
admissible when $0 < C < \infty$ and every real random variable $X$ on a probability space that
is measurable and integrable, has mean $0$ and satisfies $\mathbb{P}(|X| > t) \le 2e^{-t^2/2}$ for
all $t \ge 0$ is dominated by $\sqrt{C}\,G$ in the convex order, with $G$ a standard Gaussian;
a real random variable $X$ on a probability space is dominated by $Y$ in the convex order when
$\mathbb{E} f(X) \le \mathbb{E} f(Y)$ for every convex $f : \mathbb{R} \to \mathbb{R}$ such that
$f(X)$ and $f(Y)$ are integrable.

Source: Davis–Power (2026), Theorem 1, sharpness for every admissible variance factor. -/
public theorem davisPowerSharpLower (C : ENNReal) (hC : IsAdmissibleConstant C) :
    ENNReal.ofReal (davisPowerC0 ^ 2) ≤ C
    := by
  obtain ⟨q, hq, _⟩ := davisPowerSystem_existsUnique
  obtain ⟨hnonneg, hle⟩ := davisPowerC0_bounds q hq
  let c := Real.sqrt C.toReal
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hqc := solution_c0_le_of_signedRadius_dominated q hq hc
    (hC.2.2 ℝ (expMeasure 1) (signedRadius q.a) (signedRadius_subgaussian q hq))
  have hscale := hle.trans hqc
  have hsquare : davisPowerC0 ^ 2 ≤ C.toReal := by
    have hs : c ^ 2 = C.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    nlinarith
  calc ENNReal.ofReal (davisPowerC0 ^ 2) ≤ ENNReal.ofReal C.toReal :=
      ENNReal.ofReal_le_ofReal hsquare
    _ = C := ENNReal.ofReal_toReal hC.1

/-- **Davis–Power extremal variable.** Let $c_0$ be the Davis–Power constant and $G$ a standard
Gaussian, and say that a real random variable $X$ is dominated by $Y$ in the convex order when
$\mathbb{E} f(X) \le \mathbb{E} f(Y)$ for every convex $f : \mathbb{R} \to \mathbb{R}$ such that
$f(X)$ and $f(Y)$ are integrable. There is a real random variable $X$ on a probability space that
is measurable and integrable, has mean $0$ and satisfies $\mathbb{P}(|X| > t) \le 2e^{-t^2/2}$ for
all $t \ge 0$, whose tail saturates the capped envelope,
$\mathbb{P}(|X| > t) = \min(1, 2e^{-t^2/2})$ for every $t \ge 0$, and such that for every real $c$
with $0 < c < c_0$, $X$ is not dominated by $cG$ in the convex order.

Source: Davis–Power (2026), the tail-saturating extremizer and smaller-factor sharpness. -/
public theorem davisPowerExtremalAttainment :
    ∃ (Ω : Type) (m : MeasurableSpace Ω)
      (μ : @Measure Ω m) (hμ : @IsProbabilityMeasure Ω m μ) (X : Ω → ℝ),
      @IsOneSubGaussianTail Ω m μ hμ X ∧ SaturatesGaussianTail μ X ∧
        ∀ c : ℝ, 0 < c → c < davisPowerC0 →
          ¬ConvexDominated μ X (gaussianReal 0 1) (fun g : ℝ => c * g) := by
  obtain ⟨q, hq, _⟩ := davisPowerSystem_existsUnique
  refine ⟨ℝ, inferInstance, expMeasure 1, inferInstance, signedRadius q.a,
    signedRadius_subgaussian q hq, signedRadius_saturates q.a, ?_⟩
  intro c hc hlt hdom
  have hqc := solution_c0_le_of_signedRadius_dominated q hq hc.le hdom
  exact (not_lt_of_ge ((davisPowerC0_bounds q hq).2.trans hqc)) hlt

end MathlibExt.Probability.ConvexSubGaussianComparisonWanted
