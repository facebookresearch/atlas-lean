/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

private lemma integrableTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hi : Integrable X μ) :
    IntegrableOn (fun t : ℝ => μ.real {x | t < |X x|}) (Ioi 0) := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (show Antitone (fun t : ℝ => μ {x | t < |X x|}) from
      fun _ _ h => measure_mono fun _ h' => h.trans_lt h').measurable.aemeasurable
  · rw [← lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun x => abs_nonneg (X x))
      hi.abs.aemeasurable]
    exact hi.abs.lintegral_lt_top.ne

/-- **An integrable cubic tail error gives an explicit first absolute moment bound.**
Suppose two integrable real scores, possibly on different probability spaces, have
absolute-tail probabilities differing by at most $e/(1+t^3)$ for every $t>0$. Their
first absolute moments then differ by at most $3e/2$. Here a tail uses the strict event
$|X|>t$ for both scores; the bound is on the difference of these probabilities, not on
the absolute tails separately. No independence or coupling is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.31(d), p. 137, which asks to use a nonuniform Berry–Esseen
estimate for the first absolute moment of a regular weighted sign sum. The general bounds, with
factor 3/2 for an absolute-tail error and factor 3 for a CDF error (including laws with atoms),
are proved here. The Berry–Esseen estimate itself is not claimed. -/
theorem nonuniform_absolute_moment_transfer {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ}
    {X : Ω → ℝ} {Y : Γ → ℝ} (hi : Integrable X μ) (hj : Integrable Y ν) {e : ℝ} (he : 0 ≤ e)
    (err : ∀ t > 0, |μ.real {x | t < |X x|} - ν.real {y | t < |Y y|}| ≤ e / (1 + t ^ 3)) :
    |(∫ x, |X x| ∂μ) - ∫ y, |Y y| ∂ν| ≤ 3*e/2 := by
  let d := fun t : ℝ => μ.real {x | t < |X x|}-ν.real {y | t < |Y y|}
  let A := Ioc (0:ℝ) 1; let B := Ioi (1:ℝ)
  have split : Ioi (0:ℝ)= A∪B := by ext x; simp [A,B]
  have dj : Disjoint A B := disjoint_left.mpr fun x ha hb => (not_lt_of_ge ha.2) hb
  have ih := integrableTail hi; have ij := integrableTail hj
  have id : IntegrableOn d (Ioi 0) := ih.sub ij
  have int : IntegrableOn (fun t => |d t|) (Ioi 0) := id.abs
  rw [split,integrableOn_union] at int
  have leA : ∫ t in A, |d t| ≤ e := by
    have fin : volume A ≠ ⊤ := by
      rw [show A=Ioc 0 1 from rfl,Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have le := setIntegral_mono_on int.1 (g := fun _ : ℝ => e) (integrableOn_const fin)
      measurableSet_Ioc (fun t ht => (err t ht.1).trans
        (div_le_self he (by nlinarith [pow_nonneg ht.1.le 3])))
    simpa [A,Real.volume_real_Ioc] using le
  have powInt := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) (by norm_num : (0:ℝ)<1)
  have leB : ∫ t in B, |d t| ≤ e/2 := by
    have le := setIntegral_mono_on int.2 (powInt.const_mul e) measurableSet_Ioi (fun t ht => by
      have tp : 0<t := zero_lt_one.trans ht
      apply (err t tp).trans
      rw [show (-3:ℝ)=-(3:ℕ) by norm_num,rpow_neg (by positivity),rpow_natCast,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left he (pow_pos tp _) (by linarith))
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at le
    norm_num at le; linarith only [le]
  rw [hi.abs.integral_eq_integral_meas_lt (ae_of_all _ fun x => abs_nonneg (X x)),
    hj.abs.integral_eq_integral_meas_lt (ae_of_all _ fun y => abs_nonneg (Y y)),
    ← integral_sub ih ij]
  change |∫ t in Ioi 0,d t| ≤ _
  apply (abs_integral_le_integral_abs ..).trans
  rw [split,setIntegral_union dj measurableSet_Ioi int.1 int.2]; linarith only [leA,leB]


private lemma openRayLimit (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (cdf μ) (𝓝[<] x) (𝓝 (μ.real (Iio x))) := by
  have l := (monotone_cdf μ).tendsto_leftLim x
  have p : 0 ≤ Function.leftLim (cdf μ) x := le_of_tendsto_of_tendsto tendsto_const_nhds l
    (Eventually.of_forall fun t => cdf_nonneg μ t)
  have mass : μ.real (Iio x) = Function.leftLim (cdf μ) x := by
    rw [measureReal_def,← measure_cdf (μ := μ),
      StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot μ),sub_zero,
      ENNReal.toReal_ofReal p,measure_cdf]
  rwa [mass]

/-- **A nonuniform CDF comparison controls the first absolute moment without atom assumptions.**
Suppose two probability laws on the real line have finite first absolute moments and their
CDFs differ at each $u$ by at most $e/(1+|u|^3)$. Their first absolute moments differ by
at most $3e$. Taking left limits at negative thresholds keeps the bound valid even when
the two laws have different atoms. The comparison of CDFs is a hypothesis.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.31(d), p. 137, which asks to use a nonuniform Berry–Esseen
estimate for the first absolute moment of a regular weighted sign sum. The general bounds, with
factor 3/2 for an absolute-tail error and factor 3 for a CDF error (including laws with atoms),
are proved here. The Berry–Esseen estimate itself is not claimed. -/
theorem cubic_cdf_absolute_moment_gap (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hm : Integrable id μ) (hn : Integrable id ν) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ t : ℝ, |cdf μ t - cdf ν t| ≤ e / (1 + |t| ^ 3)) :
    |(∫ x, |x| ∂μ) - ∫ x, |x| ∂ν| ≤ 3 * e := by
  have ray (t : ℝ) : |μ.real (Iio t)-ν.real (Iio t)| ≤ e/(1+|t|^3) := by
    have h := ((openRayLimit μ t).sub (openRayLimit ν t)).abs
    have cont : ContinuousAt (fun x : ℝ => e/(1+|x|^3)) t := by fun_prop (disch := positivity)
    exact le_of_tendsto_of_tendsto h (cont.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall herr)
  have tail (m : Measure ℝ) [IsProbabilityMeasure m] {t : ℝ} (ht : 0<t) :
      m.real {x : ℝ | t < |id x|} = m.real (Iio (-t)) + (1-cdf m t) := by
    have seteq : {x : ℝ | t < |id x|}= Iio (-t) ∪ Ioi t := by
      ext x; change t < |x| ↔ x < -t ∨ t < x; rw [lt_abs]
      constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
    have dis : Disjoint (Iio (-t)) (Ioi t) := disjoint_left.mpr fun x hx hy => by
      change x < -t at hx; change t < x at hy; linarith
    rw [seteq,measureReal_union dis measurableSet_Ioi,← compl_Iic,probReal_compl_eq_one_sub
      measurableSet_Iic,cdf_eq_real]
  have bound := nonuniform_absolute_moment_transfer hm hn (e := 2*e) (by positivity) (by
    intro t ht; rw [tail μ ht,tail ν ht]
    have h := ray (-t); rw [abs_neg,abs_of_pos ht] at h
    have h' := herr t; rw [abs_of_pos ht] at h'
    rcases abs_le.mp h with ⟨a,b⟩; rcases abs_le.mp h' with ⟨c,d⟩
    rw [mul_div_assoc]; apply abs_le.mpr; constructor <;> linarith only [a,b,c,d])
  change |(∫ x, |x| ∂μ) - ∫ x, |x| ∂ν| ≤ 3*(2*e)/2 at bound; linarith only [bound]

end MathlibExt.Complexity
