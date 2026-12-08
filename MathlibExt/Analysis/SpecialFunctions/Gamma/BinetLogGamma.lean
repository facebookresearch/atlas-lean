/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Binet's first integral formula for `log Γ(1 / N)`

Proves `MetaMathlibExt.integral_exp_div_one_sub_exp_sub_eq_log_Gamma` (Bal, Haraldson, Males and
Thompson, *Jensen Polynomials Associated with Wright's Circle Method: Hyperbolicity and Turán
Inequalities*, INTEGERS 25 (2025), Article A36, Lemma 2): for every real `N > 0`,

`∫ x in Set.Ioi 0, (exp (-x) / (x * (1 - exp (-(N * x)))) - 1 / (N * x ^ 2)`
`  - (1 / 2 - 1 / N) * exp (-x) / x)`
`= log (Γ (1 / N)) + (1 / 2 - 1 / N) * log (1 / N) - (1 / 2) * log (2π)`.

Route:
* Substitute `u = N * x` (`z = 1 / N > 0`) to express the integral as `∫ u > 0, binetG z u`.
* Split `binetG z u = binetH u * e^{-zu} - (1 - e^{-zu} - zu e^{-zu}) / u²`, where
  `0 ≤ binetH u ≤ 1 / 2` on `u > 0` and `∫_{u > 0} (1 - e^{-zu} - zu e^{-zu}) / u² du = z`,
  giving `(∫ u > 0, binetG z u) + z → 0` as `z → ∞`.
* By Frullani's integral (`frullani_exp`, proved via Fubini on `Ioc a b × Ioi 0`), the difference
  `D(z) = (∫ u > 0, binetG z u) - (log Γ(z) + (1/2 - z) log z - (1/2) log(2π))` satisfies
  `D(z + 1) = D(z)` for all `z > 0`.
* Combining Stirling's formula (`Stirling.tendsto_stirlingSeq_sqrt_pi`) with log-convexity of `Γ`
  (`Real.convexOn_log_Gamma`) gives `D(z + n) → 0` as `n → ∞`, hence `D(z) = 0`.
-/

open Filter MeasureTheory Real Set Topology

namespace MetaMathlibExt.BinetLogGamma

/-- The Binet kernel `h(u) = (1/(1 - e^{-u}) - 1/u - 1/2) / u`. -/
private noncomputable def binetH (u : ℝ) : ℝ :=
  (1 / (1 - Real.exp (-u)) - 1 / u - 1 / 2) / u

/-- The shifted Binet integrand `g(z, u) = e^{-zu}/(u(1-e^{-u})) - 1/u^2 - (1/2 - z) e^{-zu}/u`. -/
private noncomputable def binetG (z u : ℝ) : ℝ :=
  Real.exp (-(z * u)) / (u * (1 - Real.exp (-u))) - 1 / u ^ 2 -
    (1 / 2 - z) * Real.exp (-(z * u)) / u

private lemma binetH_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ binetH u := by
  unfold binetH
  apply div_nonneg _ hu.le
  have he : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have he' : 0 < Real.exp u - 1 := by linarith
  have h1 : 1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
    rw [Real.exp_neg]; field_simp
  rw [h1, one_div_div]
  have haux : 0 ≤ (u - 2) * Real.exp u + (u + 2) := by
    have hmono : MonotoneOn (fun t : ℝ => (t - 2) * Real.exp t + (t + 2)) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      · fun_prop
      · intro t _
        have hd : HasDerivAt (fun t : ℝ => (t - 2) * Real.exp t + (t + 2))
            ((t - 1) * Real.exp t + 1) t := by
          have ha : HasDerivAt (fun t : ℝ => (t - 2) * Real.exp t)
              (1 * Real.exp t + (t - 2) * Real.exp t) t :=
            ((hasDerivAt_id t).sub_const 2).mul (Real.hasDerivAt_exp t)
          have hb : HasDerivAt (fun t : ℝ => t + 2) 1 t := (hasDerivAt_id t).add_const 2
          exact (ha.add hb).congr_deriv (by ring)
        exact hd.hasDerivWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        have hmono2 : MonotoneOn (fun s : ℝ => (s - 1) * Real.exp s + 1) (Ici 0) := by
          apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          · fun_prop
          · intro s _
            have hd2 : HasDerivAt (fun s : ℝ => (s - 1) * Real.exp s + 1)
                (s * Real.exp s) s := by
              have ha : HasDerivAt (fun s : ℝ => (s - 1) * Real.exp s)
                  (1 * Real.exp s + (s - 1) * Real.exp s) s :=
                ((hasDerivAt_id s).sub_const 1).mul (Real.hasDerivAt_exp s)
              exact (ha.add_const 1).congr_deriv (by ring)
            exact hd2.hasDerivWithinAt
          · intro s hs
            have hs0 : 0 ≤ s := interior_subset hs
            positivity
        simpa using hmono2 Set.self_mem_Ici ht0 ht0
    simpa using hmono Set.self_mem_Ici hu.le hu.le
  have : Real.exp u / (Real.exp u - 1) - 1 / u - 1 / 2 =
      ((u - 2) * Real.exp u + (u + 2)) / (2 * u * (Real.exp u - 1)) := by
    field_simp; ring
  rw [this]
  positivity

private lemma binetH_le_half {u : ℝ} (hu : 0 < u) : binetH u ≤ 1 / 2 := by
  unfold binetH
  rw [div_le_iff₀ hu]
  have he : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have he' : 0 < Real.exp u - 1 := by linarith
  have h1 : 1 - Real.exp (-u) = (Real.exp u - 1) / Real.exp u := by
    rw [Real.exp_neg]; field_simp
  rw [h1, one_div_div]
  have haux : 0 ≤ (u ^ 2 - u + 2) * Real.exp u - (u ^ 2 + u + 2) := by
    have hmono : MonotoneOn (fun t : ℝ => (t ^ 2 - t + 2) * Real.exp t - (t ^ 2 + t + 2))
        (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      · fun_prop
      · intro t _
        have hd : HasDerivAt (fun t : ℝ => (t ^ 2 - t + 2) * Real.exp t - (t ^ 2 + t + 2))
            ((t ^ 2 + t + 1) * Real.exp t - (2 * t + 1)) t := by
          have hp1 : HasDerivAt (fun t : ℝ => t ^ 2 - t + 2) (2 * t - 1) t :=
            (((hasDerivAt_pow 2 t).sub (hasDerivAt_id t)).add_const 2).congr_deriv (by ring)
          have hp : HasDerivAt (fun t : ℝ => (t ^ 2 - t + 2) * Real.exp t)
              ((2 * t - 1) * Real.exp t + (t ^ 2 - t + 2) * Real.exp t) t :=
            hp1.mul (Real.hasDerivAt_exp t)
          have hq : HasDerivAt (fun t : ℝ => t ^ 2 + t + 2) (2 * t + 1) t :=
            (((hasDerivAt_pow 2 t).add (hasDerivAt_id t)).add_const 2).congr_deriv (by ring)
          exact (hp.sub hq).congr_deriv (by ring)
        exact hd.hasDerivWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := interior_subset ht
        have h1 : 2 * t + 1 ≤ (t ^ 2 + t + 1) * (1 + t) := by nlinarith
        have h2 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        nlinarith [sq_nonneg t]
    simpa using hmono Set.self_mem_Ici hu.le hu.le
  have : 1 / 2 * u - (Real.exp u / (Real.exp u - 1) - 1 / u - 1 / 2) =
      ((u ^ 2 - u + 2) * Real.exp u - (u ^ 2 + u + 2)) / (2 * u * (Real.exp u - 1)) := by
    field_simp; ring
  have hpos : 0 ≤ 1 / 2 * u - (Real.exp u / (Real.exp u - 1) - 1 / u - 1 / 2) := by
    rw [this]; positivity
  linarith

private lemma binetG_eq (z u : ℝ) :
    binetG z u = binetH u * Real.exp (-(z * u)) -
      (1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u))) / u ^ 2 := by
  by_cases hu : u = 0
  · simp [binetG, binetH, hu]
  · unfold binetG binetH
    field_simp
    ring

private lemma integrableOn_exp_neg_mul {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => Real.exp (-(z * u))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (by linarith : -z < 0) 0
  exact h.congr_fun (fun u _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi

private lemma integral_exp_neg_mul {z : ℝ} (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) = z⁻¹ := by
  have h := integral_exp_mul_Ioi (by linarith : -z < 0) 0
  have heq : ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-z * u) :=
    setIntegral_congr_fun measurableSet_Ioi (fun u _ => by congr 1; ring)
  rw [heq, h]
  simp [div_eq_mul_inv]

private lemma integrableOn_binetH_mul_exp {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => binetH u * Real.exp (-(z * u))) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-(z * u))) (Ioi 0) :=
    (integrableOn_exp_neg_mul hz).const_mul (1 / 2)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold binetH; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (binetH_nonneg hu) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (binetH_le_half hu) (Real.exp_pos _).le

private lemma integrableOn_one_sub_exp_sub_mul_div_sq {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => (1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u))) / u ^ 2)
      (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hdom : IntegrableOn (fun _ : ℝ => z ^ 2 / 2) (Ioc 0 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ 1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u)) := by
      have h1 : 1 + z * u ≤ Real.exp (z * u) := by linarith [Real.add_one_le_exp (z * u)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(z * u))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    rw [abs_of_nonneg (div_nonneg hnn (sq_nonneg u)), div_le_iff₀ (sq_pos_of_pos hu0)]
    have hupper : 1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u)) ≤ (z * u) ^ 2 / 2 := by
      have hmono : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - (1 - Real.exp (-t) - t * Real.exp (-t)))
          (Ici 0) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        · fun_prop
        · intro t _
          have ha : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
            simpa using (hasDerivAt_pow 2 t).div_const 2
          have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t :=
            (hasDerivAt_neg t).exp.congr_deriv (by ring)
          have hmul : HasDerivAt (fun t : ℝ => t * Real.exp (-t))
              (1 * Real.exp (-t) + t * (-Real.exp (-t))) t := (hasDerivAt_id t).mul hexp
          have hb : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t) - t * Real.exp (-t))
              (t * Real.exp (-t)) t :=
            ((hexp.const_sub 1).sub hmul).congr_deriv (by ring)
          exact (ha.sub hb).hasDerivWithinAt
        · intro t ht
          have ht0 : 0 ≤ t := interior_subset ht
          have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith
      have := hmono Set.self_mem_Ici (mul_nonneg hz.le hu0.le) (mul_nonneg hz.le hu0.le)
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, zero_mul,
        sub_self] at this
      linarith
    linarith
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ 1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u)) := by
      have h1 : 1 + z * u ≤ Real.exp (z * u) := by linarith [Real.add_one_le_exp (z * u)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(z * u))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    rw [abs_of_nonneg (div_nonneg hnn (sq_nonneg u)), Real.rpow_neg hu0.le, ← one_div]
    norm_cast
    apply div_le_div_of_nonneg_right _ (sq_nonneg u)
    have : 0 ≤ Real.exp (-(z * u)) + z * u * Real.exp (-(z * u)) := by positivity
    linarith

private lemma integral_one_sub_exp_sub_mul_div_sq {z : ℝ} (hz : 0 < z) :
    ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u))) / u ^ 2 = z := by
  let f : ℝ → ℝ := fun u => (1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u))) / u ^ 2
  let F : ℝ → ℝ := fun t => -(1 - Real.exp (-(z * t))) / t
  have hderiv : ∀ u > 0, HasDerivAt F (f u) u := by
    intro u hu
    have hu' : u ≠ 0 := ne_of_gt hu
    have hlin : HasDerivAt (fun t : ℝ => -(z * t)) (-z) u :=
      (((hasDerivAt_id u).const_mul z).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(z * t))) (Real.exp (-(z * u)) * -z) u :=
      hlin.exp
    have hnum : HasDerivAt (fun t : ℝ => -(1 - Real.exp (-(z * t))))
        (-z * Real.exp (-(z * u))) u :=
      ((hexp.const_sub 1).neg).congr_deriv (by ring)
    have hdiv := hnum.div (hasDerivAt_id u) hu'
    refine hdiv.congr_deriv ?_
    simp only [f, id_eq]
    field_simp; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(z * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
    have h3 : Tendsto (fun t : ℝ => -(1 - Real.exp (-(z * t))) * (1 / t)) atTop
        (𝓝 (-(1 - 0) * 0)) :=
      ((h2.const_sub 1).neg).mul (tendsto_const_nhds.div_atTop tendsto_id)
    simpa [F, div_eq_mul_inv] using h3
  have hint : IntegrableOn f (Ioi 0) := integrableOn_one_sub_exp_sub_mul_div_sq hz
  have htail : ∀ a > 0, ∫ u in Ioi a, f u = -F a := by
    intro a ha
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun u hu => hderiv u (lt_of_lt_of_le ha hu))
      (hint.mono_set (Ioi_subset_Ioi ha.le)) htop
    linarith
  have hzero : Tendsto (fun a : ℝ => -F a) (𝓝[>] 0) (𝓝 z) := by
    have hlin : HasDerivAt (fun t : ℝ => -(z * t)) (-z) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul z).neg).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ => Real.exp (-(z * t))) (-z) 0 := by
      simpa using hlin.exp
    have hsl : Tendsto (fun x : ℝ => -(x⁻¹ * (Real.exp (-(z * x)) - 1))) (𝓝[>] 0) (𝓝 z) := by
      simpa using hd.tendsto_slope_zero_right.neg
    refine hsl.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : t ≠ 0 := ne_of_gt ht
    simp only [F]
    field_simp; ring
  have hlim : Tendsto (fun a : ℝ => ∫ u in Ioi a, f u) (𝓝[>] 0) (𝓝 (∫ u in Ioi 0, f u)) := by
    have hdom : Tendsto (fun a : ℝ => ∫ u in Ioi (0 : ℝ), Set.indicator (Ioi a) f u) (𝓝[>] 0)
        (𝓝 (∫ u in Ioi (0 : ℝ), f u)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖) ?_ ?_ hint.norm ?_
      · exact eventually_nhdsWithin_of_forall fun a _ =>
          hint.aestronglyMeasurable.indicator measurableSet_Ioi
      · exact eventually_nhdsWithin_of_forall fun a _ => ae_of_all _ fun u =>
          norm_indicator_le_norm_self f u
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), Set.indicator (Ioi a) f u = f u := by
          filter_upwards [Ioo_mem_nhdsGT hu] with a ha
          exact Set.indicator_of_mem ha.2 f
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    refine hdom.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (le_of_lt ha)]
  exact tendsto_nhds_unique hlim
    (hzero.congr' (eventually_nhdsWithin_of_forall fun a ha => (htail a ha).symm))

private lemma integrableOn_binetG {z : ℝ} (hz : 0 < z) :
    IntegrableOn (binetG z) (Ioi 0) := by
  have := (integrableOn_binetH_mul_exp hz).sub (integrableOn_one_sub_exp_sub_mul_div_sq hz)
  exact this.congr_fun (fun u _ => (binetG_eq z u).symm) measurableSet_Ioi

private lemma frullani_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u = Real.log (b / a) := by
  wlog hab : a ≤ b generalizing a b
  · have hlt : b ≤ a := le_of_not_ge hab
    have h := this hb ha hlt
    have hneg : (fun u : ℝ => (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u) =
        fun u => -((Real.exp (-(b * u)) - Real.exp (-(a * u))) / u) := by
      ext u; ring
    rw [hneg, integral_neg, h, ← Real.log_inv, inv_div]
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ∫ t in Ioc a b, Real.exp (-(t * u)) = (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u := by
    intro u hu
    have hu' : u ≠ 0 := ne_of_gt hu
    rw [← intervalIntegral.integral_of_le hab]
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ => -Real.exp (-(s * u)) / u)
        (Real.exp (-(t * u))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => -(s * u)) (-u) t :=
        (((hasDerivAt_id t).mul_const u).neg).congr_deriv (by ring)
      have h2 := h1.exp
      exact ((h2.neg).div_const u).congr_deriv (by field_simp)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    rw [hftc]; ring
  have hint : Integrable (Function.uncurry fun t u : ℝ => Real.exp (-(t * u)))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-(a * p.2)))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc a b)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h2 : Integrable (fun u : ℝ => Real.exp (-(a * u))) (volume.restrict (Ioi 0)) :=
        integrableOn_exp_neg_mul ha
      simpa using h1.mul_prod h2
    refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ⟨t, u⟩ hp
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : a * u ≤ t * u := mul_le_mul_of_nonneg_right hp.1.1.le hp.2.le
    linarith
  have hswap := integral_integral_swap hint
  have h1 : ∫ u in Ioi (0 : ℝ), (Real.exp (-(a * u)) - Real.exp (-(b * u))) / u =
      ∫ u in Ioi (0 : ℝ), ∫ t in Ioc a b, Real.exp (-(t * u)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun u hu => (hinner u hu).symm)
  rw [h1, ← hswap]
  have h2 : ∀ t ∈ Ioc a b, ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) = t⁻¹ := by
    intro t ht
    exact integral_exp_neg_mul (lt_trans ha ht.1)
  rw [setIntegral_congr_fun measurableSet_Ioc h2, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha hb]

private lemma binetInt_add_one {z : ℝ} (hz : 0 < z) :
    (∫ u in Ioi (0 : ℝ), binetG (z + 1) u) - (∫ u in Ioi (0 : ℝ), binetG z u) =
      (z + 1 / 2) * Real.log (z / (z + 1)) := by
  have hz1 : 0 < z + 1 := by linarith
  rw [← integral_sub (integrableOn_binetG hz1) (integrableOn_binetG hz)]
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      binetG (z + 1) u - binetG z u =
        (z + 1 / 2) * ((Real.exp (-((z + 1) * u)) - Real.exp (-(z * u))) / u) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hu' : u ≠ 0 := ne_of_gt hu0
    have hexp : 1 - Real.exp (-u) ≠ 0 :=
      ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    unfold binetG
    have hmul : Real.exp (-((z + 1) * u)) = Real.exp (-(z * u)) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, frullani_exp hz1 hz]

private lemma binetInt_add_self_tendsto :
    Tendsto (fun z : ℝ => (∫ u in Ioi (0 : ℝ), binetG z u) + z) atTop (𝓝 0) := by
  have heq : ∀ z > 0, (∫ u in Ioi (0 : ℝ), binetG z u) + z =
      ∫ u in Ioi (0 : ℝ), binetH u * Real.exp (-(z * u)) := by
    intro z hz
    have h1 : ∫ u in Ioi (0 : ℝ), binetG z u =
        (∫ u in Ioi (0 : ℝ), binetH u * Real.exp (-(z * u))) -
        (∫ u in Ioi (0 : ℝ), (1 - Real.exp (-(z * u)) - z * u * Real.exp (-(z * u))) / u ^ 2) := by
      rw [← integral_sub (integrableOn_binetH_mul_exp hz)
        (integrableOn_one_sub_exp_sub_mul_div_sq hz)]
      exact setIntegral_congr_fun measurableSet_Ioi (fun u _ => binetG_eq z u)
    rw [h1, integral_one_sub_exp_sub_mul_div_sq hz]
    ring
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun z hz => ?_⟩)
    (eventually_atTop.mpr ⟨1, fun z hz => ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun z : ℝ => (1 / 2 : ℝ) / z) atTop (𝓝 0))
  · have hz0 : 0 < z := by linarith
    rw [heq z hz0]
    exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (binetH_nonneg hu) (Real.exp_pos _).le
  · have hz0 : 0 < z := by linarith
    rw [heq z hz0]
    have hle : ∫ u in Ioi (0 : ℝ), binetH u * Real.exp (-(z * u)) ≤
        ∫ u in Ioi (0 : ℝ), (1 / 2 : ℝ) * Real.exp (-(z * u)) := by
      apply setIntegral_mono_on (integrableOn_binetH_mul_exp hz0)
      · exact (integrableOn_exp_neg_mul hz0).const_mul (1 / 2)
      · exact measurableSet_Ioi
      · intro u hu
        exact mul_le_mul_of_nonneg_right (binetH_le_half hu) (Real.exp_pos _).le
    rw [integral_const_mul, integral_exp_neg_mul hz0] at hle
    simpa [div_eq_mul_inv] using hle

/-- Gautschi-type log-convexity bound: for `t ∈ [0, 1]`,
`log Γ(n + t) - (log Γ(n) + t log n) → 0`. -/
private lemma tendsto_log_Gamma_add_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n : ℕ => Real.log (Real.Gamma ((n : ℝ) + t)) -
      (Real.log (Real.Gamma (n : ℝ)) + t * Real.log (n : ℝ))) atTop (𝓝 0) := by
  have hconv := Real.convexOn_log_Gamma
  have hupper : ∀ n : ℕ, 1 ≤ n →
      Real.log (Real.Gamma ((n : ℝ) + t)) -
        (Real.log (Real.Gamma (n : ℝ)) + t * Real.log (n : ℝ)) ≤ 0 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := hconv.2 (mem_Ioi.mpr hn0) (mem_Ioi.mpr (by linarith : (0 : ℝ) < n + 1))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    have hcomb : (1 - t) • (n : ℝ) + t • ((n : ℝ) + 1) = (n : ℝ) + t := by simp; ring
    rw [hcomb] at h1
    simp only [smul_eq_mul, Function.comp_apply] at h1
    rw [Real.Gamma_add_one hn0.ne', Real.log_mul hn0.ne' (Real.Gamma_pos_of_pos hn0).ne'] at h1
    linarith
  have hlower : ∀ n : ℕ, 1 ≤ n →
      -(1 - t) * Real.log (1 + t / (n : ℝ)) ≤
        Real.log (Real.Gamma ((n : ℝ) + t)) -
          (Real.log (Real.Gamma (n : ℝ)) + t * Real.log (n : ℝ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hnt0 : (0 : ℝ) < (n : ℝ) + t := by linarith
    have h1 := hconv.2 (mem_Ioi.mpr hnt0) (mem_Ioi.mpr (by linarith : (0 : ℝ) < (n : ℝ) + t + 1))
      ht0 (sub_nonneg.mpr ht1) (by ring)
    have hcomb : t • ((n : ℝ) + t) + (1 - t) • ((n : ℝ) + t + 1) = (n : ℝ) + 1 := by simp; ring
    rw [hcomb] at h1
    simp only [smul_eq_mul, Function.comp_apply] at h1
    rw [Real.Gamma_add_one hn0.ne', Real.log_mul hn0.ne' (Real.Gamma_pos_of_pos hn0).ne',
      Real.Gamma_add_one hnt0.ne', Real.log_mul hnt0.ne' (Real.Gamma_pos_of_pos hnt0).ne'] at h1
    have hdiv : Real.log ((n : ℝ) + t) - Real.log (n : ℝ) = Real.log (1 + t / (n : ℝ)) := by
      rw [← Real.log_div hnt0.ne' hn0.ne']
      congr 1; field_simp
    nlinarith
  have htend_lo : Tendsto (fun n : ℕ => -(1 - t) * Real.log (1 + t / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 + t / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => Real.log (1 + t / (n : ℝ))) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h1)
    simpa [Real.log_one] using h2.const_mul (-(1 - t))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, hlower⟩) (eventually_atTop.mpr ⟨1, hupper⟩)

private lemma tendsto_stirling_nat :
    Tendsto (fun n : ℕ => Real.log (Real.Gamma (n : ℝ)) + (1 / 2 - (n : ℝ)) * Real.log (n : ℝ) -
      1 / 2 * Real.log (2 * Real.pi) + (n : ℝ)) atTop (𝓝 0) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlog := ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hst)
  have h0 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (√Real.pi))
      atTop (𝓝 0) := by
    simpa [sub_self] using hlog.sub_const (Real.log (√Real.pi))
  refine h0.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn0.ne']
  rw [Stirling.stirlingSeq, hfac]
  have hG : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn0
  have hden : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [Real.log_div (by positivity) hden.ne',
    Real.log_mul hn0.ne' hG.ne',
    Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul two_ne_zero hn0.ne',
    Real.log_pow, Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt Real.pi_pos.le, Real.log_mul two_ne_zero Real.pi_pos.ne']
  ring

private lemma tendsto_gamma_asymp_shift {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ => Real.log (Real.Gamma (z + n)) +
      (1 / 2 - (z + n)) * Real.log (z + n) - 1 / 2 * Real.log (2 * Real.pi) + (z + n))
      atTop (𝓝 0) := by
  set k : ℕ := ⌊z⌋₊
  set t : ℝ := z - k
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hz.le)
  have ht1 : t ≤ 1 := by
    have := Nat.lt_floor_add_one z
    linarith
  suffices h : Tendsto (fun m : ℕ => Real.log (Real.Gamma ((m : ℝ) + t)) +
      (1 / 2 - ((m : ℝ) + t)) * Real.log ((m : ℝ) + t) -
      1 / 2 * Real.log (2 * Real.pi) + ((m : ℝ) + t)) atTop (𝓝 0) by
    have hcomp := h.comp (tendsto_add_atTop_nat k)
    refine hcomp.congr fun n => ?_
    have heq : ((n + k : ℕ) : ℝ) + t = z + (n : ℝ) := by push_cast; simp [t]; ring
    simp only [Function.comp_apply, heq]
  have h1 := tendsto_stirling_nat
  have h2 := tendsto_log_Gamma_add_sub ht0 ht1
  have h3 : Tendsto (fun m : ℕ => (1 / 2 - ((m : ℝ) + t)) * Real.log (1 + t / (m : ℝ)) + t)
      atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (1 + t / (m : ℝ))) atTop (𝓝 t) := by
      have hd : HasDerivAt (fun x : ℝ => Real.log (1 + t * x)) t 0 := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + t * x) t 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).const_add 1
        simpa using hlin.log (by norm_num : (1 : ℝ) + t * 0 ≠ 0)
      have hsl := hd.tendsto_slope_zero_right.comp
        (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)
      refine hsl.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      simp only [Function.comp_apply, smul_eq_mul, zero_add, mul_zero, add_zero, Real.log_one,
        sub_zero, inv_inv, div_eq_mul_inv]
    have hrest : Tendsto (fun m : ℕ => (1 / 2 - t) * Real.log (1 + t / (m : ℝ))) atTop (𝓝 0) := by
      have ha : Tendsto (fun m : ℕ => 1 + t / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hb := (Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using ha)
      simpa [Real.log_one] using hb.const_mul (1 / 2 - t)
    have hcomb : Tendsto (fun m : ℕ => (1 / 2 - t) * Real.log (1 + t / (m : ℝ)) -
        (m : ℝ) * Real.log (1 + t / (m : ℝ)) + t) atTop (𝓝 0) := by
      simpa using (hrest.sub hlog_div).add_const t
    exact hcomb.congr fun m => by ring
  have hsum : Tendsto (fun m : ℕ =>
      (Real.log (Real.Gamma (m : ℝ)) + (1 / 2 - (m : ℝ)) * Real.log (m : ℝ) -
        1 / 2 * Real.log (2 * Real.pi) + (m : ℝ)) +
      (Real.log (Real.Gamma ((m : ℝ) + t)) -
        (Real.log (Real.Gamma (m : ℝ)) + t * Real.log (m : ℝ))) +
      ((1 / 2 - ((m : ℝ) + t)) * Real.log (1 + t / (m : ℝ)) + t)) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : Real.log ((m : ℝ) + t) = Real.log (m : ℝ) + Real.log (1 + t / (m : ℝ)) := by
    rw [← Real.log_mul hm0.ne' (by positivity : (0 : ℝ) < 1 + t / (m : ℝ)).ne']
    congr 1; field_simp
  dsimp only
  rw [hdiv]; ring

end MetaMathlibExt.BinetLogGamma

namespace MetaMathlibExt

open MetaMathlibExt.BinetLogGamma

@[expose] public section

/-- **An integral formula for $\log \Gamma(1/N)$.** For every real number $N > 0$,
$$
\int_0^\infty \left( \frac{e^{-x}}{x \left(1 - e^{-N x}\right)} - \frac{1}{N x^2} -
\left( \frac{1}{2} - \frac{1}{N} \right) \frac{e^{-x}}{x} \right) dx =
\log \Gamma\left( \frac{1}{N} \right) + \left( \frac{1}{2} - \frac{1}{N} \right) \log \frac{1}{N} -
\frac{1}{2} \log (2\pi).
$$

Source: Jashan Bal, Fern Haraldson, Joshua Males and Ian Thompson, *Jensen Polynomials Associated
with Wright's Circle Method: Hyperbolicity and Turán Inequalities*, INTEGERS 25 (2025),
Article A36, Lemma 2 (`integers-2025-A36-lem-2`). -/
public theorem integral_exp_div_one_sub_exp_sub_eq_log_Gamma {N : ℝ} (hN : 0 < N) :
    ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-x) / (x * (1 - Real.exp (-(N * x)))) - 1 / (N * x ^ 2) -
          (1 / 2 - 1 / N) * Real.exp (-x) / x) =
      Real.log (Real.Gamma (1 / N)) + (1 / 2 - 1 / N) * Real.log (1 / N) -
        1 / 2 * Real.log (2 * Real.pi) := by
  set z : ℝ := 1 / N
  have hz : 0 < z := one_div_pos.mpr hN
  have hsub : ∫ x in Ioi (0 : ℝ),
        (Real.exp (-x) / (x * (1 - Real.exp (-(N * x)))) - 1 / (N * x ^ 2) -
          (1 / 2 - 1 / N) * Real.exp (-x) / x) =
      ∫ u in Ioi (0 : ℝ), binetG z u := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (binetG z) (0 : ℝ) hN
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hN' : N ≠ 0 := hN.ne'
    have hmul : ∫ u in Ioi (0 : ℝ), binetG z u = N * ∫ x in Ioi (0 : ℝ), binetG z (N * x) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hN', one_mul]
    rw [hmul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : x ≠ 0 := ne_of_gt hx
    unfold binetG
    have hzx : z * (N * x) = x := by simp [z]; field_simp
    rw [hzx]
    simp only [z]
    field_simp
  rw [hsub]
  let F : ℝ → ℝ := fun w =>
    Real.log (Real.Gamma w) + (1 / 2 - w) * Real.log w - 1 / 2 * Real.log (2 * Real.pi)
  let D : ℝ → ℝ := fun w => (∫ u in Ioi (0 : ℝ), binetG w u) - F w
  have hstep : ∀ w > 0, D (w + 1) = D w := by
    intro w hw
    have hw1 : 0 < w + 1 := by linarith
    have hF : F (w + 1) - F w = (w + 1 / 2) * Real.log (w / (w + 1)) := by
      simp only [F]
      rw [Real.Gamma_add_one hw.ne', Real.log_mul hw.ne' (Real.Gamma_pos_of_pos hw).ne',
        Real.log_div hw.ne' hw1.ne']
      ring
    have hB := binetInt_add_one hw
    simp only [D]
    linarith
  have hper : ∀ n : ℕ, D (z + n) = D z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep (z + n) (by positivity), ih]
  have htend : Tendsto (fun n : ℕ => D (z + n)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ => z + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop z tendsto_natCast_atTop_atTop
    have hB := binetInt_add_self_tendsto.comp hshift
    have hF := tendsto_gamma_asymp_shift hz
    have hsub' : Tendsto (fun n : ℕ =>
        ((∫ u in Ioi (0 : ℝ), binetG (z + n) u) + (z + n)) -
        (Real.log (Real.Gamma (z + n)) + (1 / 2 - (z + n)) * Real.log (z + n) -
          1 / 2 * Real.log (2 * Real.pi) + (z + n))) atTop (𝓝 0) := by
      simpa using hB.sub hF
    refine hsub'.congr fun n => ?_
    simp only [D, F]
    ring
  have hconst : Tendsto (fun _ : ℕ => D z) atTop (𝓝 0) :=
    htend.congr hper
  have hDz : D z = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  simp only [D, F] at hDz
  linarith

end

end MetaMathlibExt
