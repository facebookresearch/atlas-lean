/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Probability.MonteCarloRate
import MathlibExt.Probability.Statistics.EstimationRisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal
open MathlibExt.Probability (integral_sample_mean variance_sample_mean)
open MathlibExt.Probability.Statistics.EstimationRisk
  (meanSquaredError_eq_variance_add_sq_expectation_sub)

namespace InformationTheory

-- Exact risk of a scaled hit frequency. This step does not need a density.
open Classical in
private lemma hit_moments {n : ℕ} (hn : 0 < n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (W : Set ℝ) (hW : MeasurableSet W)
    (w y : ℝ) (hw : 0 < w) :
    let P := Measure.pi fun _ : Fin n => μ
    let p := μ.real W
    let Y := fun z : Fin n → ℝ =>
      w⁻¹ * ((∑ i, W.indicator (fun _ => (1 : ℝ)) (z i)) / n)
    MemLp Y 2 P ∧ (∫ z, Y z ∂P) = p / w ∧
      (∫ z, (Y z - y) ^ 2 ∂P) = (p / w - y) ^ 2 + p * (1 - p) / ((n : ℝ) * w ^ 2) := by
  classical
  intro P p Y
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g := W.indicator (fun _ => (1 : ℝ))
  let H := fun (i : Fin n) (z : Fin n → ℝ) => g (z i)
  let M := fun z : Fin n → ℝ => (∑ i, H i z) / (n : ℝ)
  have hg : Measurable g := measurable_const.indicator hW
  have lp (i) : MemLp (H i) 2 P := by
    apply MemLp.of_bound ((hg.comp (measurable_pi_apply i)).aestronglyMeasurable) 1
    exact ae_of_all _ fun z => by
      by_cases hz : z i ∈ W <;> simp [g, hz, Set.indicator]
  have mean (i) : (∫ z, H i z ∂P) = p := by
    calc
      _ = ∫ t, g t ∂μ :=
        (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.integral_comp
          (f := g) hg.aestronglyMeasurable
      _ = p := by
        rw [show g = W.indicator (fun _ => (1 : ℝ)) from rfl,
          integral_indicator_const _ hW, smul_eq_mul, mul_one]
  have ind : iIndepFun H P := iIndepFun_pi (X := fun _ => g) fun _ => hg.aemeasurable
  have varHit (i) : variance (H i) P = p * (1 - p) := by
    have sqHit (z) : H i z ^ 2 = H i z := by
      by_cases hz : z i ∈ W <;> simp [H, g, hz, Set.indicator]
    rw [variance_eq_sub (lp i)]
    change (∫ z, H i z ^ 2 ∂P) - (∫ z, H i z ∂P) ^ 2 = _
    simp_rw [sqHit, mean]
    ring
  have mM : (∫ z, M z ∂P) = p := by
    simpa only [M, Fintype.card_fin] using
      (integral_sample_mean (μ := P) (X := H)
        (fun i => (lp i).integrable one_le_two) mean)
  have vM : variance M P = p * (1 - p) / n := by
    simpa only [M, Fintype.card_fin] using
      (variance_sample_mean (μ := P) (X := H) lp ind varHit)
  have mLp : MemLp M 2 P := by
    have ht := (memLp_finsetSum univ (fun i _ => lp i)).const_mul (n : ℝ)⁻¹
    simpa only [M, Finset.sum_apply, div_eq_mul_inv, mul_comm] using ht
  have yl : MemLp Y 2 P := mLp.const_mul w⁻¹
  have my : (∫ z, Y z ∂P) = p / w := by
    change (∫ z, w⁻¹ * M z ∂P) = _
    rw [integral_const_mul, mM]
    ring
  have vy : variance Y P = p * (1 - p) / ((n : ℝ) * w ^ 2) := by
    change variance (fun z => w⁻¹ * M z) P = _
    rw [variance_const_mul, vM]
    field_simp [hw.ne', (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']
  refine ⟨yl, my, ?_⟩
  have e := meanSquaredError_eq_variance_add_sq_expectation_sub
    (μ := ⟨P, inferInstance⟩) (θ := y) yl
  change (∫ z, (Y z - y) ^ 2 ∂P) = variance Y P + ((∫ z, Y z ∂P) - y) ^ 2 at e
  rw [e, vy, my, add_comm]

open Classical in
/-- **Finite-sample risk of a boundary-corrected box density estimator.**

Let $n \ge 1$ and $0 < h \le 1$. Let $f$ be a continuous function with $\int_0^1 f = 1$ such
that, on $[0,1]$, $0 \le f \le B$ and $|f(x) - f(y)| \le L|x - y|$ for some $L \ge 0$. Take $n$
independent observations with density $f$ on $[0,1]$ (only the restriction of $f$ to $[0,1]$
is sampled). For $x \in [0,1]$, let $W_x = [\max(0, x-h), \min(1, x+h)]$, let $w_x$ be its
length, $p_x = \int_{W_x} f$, and let the estimate at $x$ be the fraction of observations in
$W_x$ divided by $w_x$. Then for every $x \in [0,1]$ the estimate has mean $p_x/w_x$, and its
mean squared error at $x$ is exactly the squared bias plus the variance,
$(p_x/w_x - f(x))^2 + p_x(1-p_x)/(n w_x^2)$. Moreover, the expected value of the integral over
$[0,1]$ of the squared error is at most $(Lh)^2 + B/(nh)$. This is an upper bound for the given
$h$; it is not by itself a rate in $n$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, §32.4, Remark 32.7, p. 624, following
Theorem 32.17, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>.
The remark identifies the box kernel and bandwidth $n^{-1/3}$ for Lipschitz
density estimation; substituting $h = n^{-1/3}$ in the bound above gives the upper
bound $(L^2 + B)n^{-2/3}$, which is not part of this theorem. The boundary normalization
and finite risk calculation are derived here; no matching lower bound is asserted. -/
theorem boundary_corrected_box_density_risk (n : ℕ) (hn : 0 < n)
    (f : ℝ → ℝ) (hf : Continuous f) {B L h : ℝ} (hL : 0 ≤ L)
    (hh : 0 < h) (hh₁ : h ≤ 1)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ B)
    (hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hnorm : (∫ x in Icc (0 : ℝ) 1, f x) = 1) :
    let μ := ((volume : Measure ℝ).restrict (Icc 0 1)).withDensity
      (fun x => ENNReal.ofReal (f x))
    let P := Measure.pi fun _ : Fin n => μ
    let W := fun x : ℝ => Icc (max 0 (x - h)) (min 1 (x + h))
    let w := fun x : ℝ => min 1 (x + h) - max 0 (x - h)
    let p := fun x => ∫ y in W x, f y
    let est := fun x (z : Fin n → ℝ) =>
      (w x)⁻¹ * ((∑ i, (W x).indicator (fun _ => (1 : ℝ)) (z i)) / n)
    (∀ x ∈ Icc (0 : ℝ) 1,
      (∫ z, est x z ∂P) = p x / w x ∧
      (∫ z, (est x z - f x) ^ 2 ∂P) =
        (p x / w x - f x) ^ 2 + p x * (1 - p x) / ((n : ℝ) * (w x) ^ 2)) ∧
    (∫⁻ z, (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((est x z - f x) ^ 2)) ∂P) ≤
      ENNReal.ofReal ((L * h) ^ 2 + B / ((n : ℝ) * h)) := by
  classical
  intro μ P W w p est
  have ifin : IntegrableOn f (Icc (0 : ℝ) 1) := hf.integrableOn_Icc
  have fnn : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with x hx using (hb x hx).1
  let _ : IsProbabilityMeasure μ := ⟨by
    change (((volume : Measure ℝ).restrict (Icc 0 1)).withDensity _) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ifin fnn, hnorm, ENNReal.ofReal_one]⟩
  have npos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have point (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      MemLp (est x) 2 P ∧ (∫ z, est x z ∂P) = p x / w x ∧
      (∫ z, (est x z - f x) ^ 2 ∂P) =
        (p x / w x - f x) ^ 2 + p x * (1 - p x) / ((n : ℝ) * (w x) ^ 2) ∧
      (∫ z, (est x z - f x) ^ 2 ∂P) ≤ (L * h) ^ 2 + B / ((n : ℝ) * h) := by
    have width : h ≤ w x := by
      change h ≤ min 1 (x + h) - max 0 (x - h)
      rw [min_def, max_def]; split_ifs <;> linarith [hx.1, hx.2]
    have wp := hh.trans_le width
    have ends : max 0 (x - h) ≤ min 1 (x + h) := by
      change 0 < min 1 (x + h) - max 0 (x - h) at wp
      linarith
    have sub : W x ⊆ Icc (0 : ℝ) 1 := fun y hy =>
      ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    have nz : ∀ᵐ y ∂(volume.restrict (W x)), 0 ≤ f y := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (show MeasurableSet (W x) from measurableSet_Icc)] with y hy using (hb y (sub hy)).1
    have wi : IntegrableOn f (W x) := hf.integrableOn_Icc
    have prob : μ.real (W x) = p x := by
      rw [measureReal_def]
      change ((((volume : Measure ℝ).restrict (Icc 0 1)).withDensity _) (W x)).toReal = _
      rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict_of_subset sub,
        ← ofReal_integral_eq_lintegral_ofReal wi nz,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae nz)]
    have constInt (c : ℝ) : (∫ _ in W x, c) = w x * c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le ends, smul_eq_mul]
    have osc (y : ℝ) (hy : y ∈ W x) : |f y - f x| ≤ L * h := by
      have a := (le_max_right 0 (x - h)).trans hy.1
      have b := hy.2.trans (min_le_right 1 (x + h))
      exact (hlip y (sub hy) x hx).trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith, by linarith⟩) hL)
    have low : w x * (f x - L * h) ≤ p x := by
      rw [← constInt]
      exact setIntegral_mono_on continuous_const.integrableOn_Icc wi measurableSet_Icc
        fun y hy => by linarith [(abs_le.mp (osc y hy)).1]
    have high : p x ≤ w x * (f x + L * h) := by
      rw [← constInt]
      exact setIntegral_mono_on wi continuous_const.integrableOn_Icc measurableSet_Icc
        fun y hy => by linarith [(abs_le.mp (osc y hy)).2]
    have cap : p x ≤ B * w x := by
      rw [mul_comm B, ← constInt]
      exact setIntegral_mono_on wi continuous_const.integrableOn_Icc measurableSet_Icc
        fun y hy => (hb y (sub hy)).2
    have bias : |p x / w x - f x| ≤ L * h := by
      have a : f x - L * h ≤ p x / w x :=
        (le_div_iff₀ wp).2 (by linarith only [low])
      have b : p x / w x ≤ f x + L * h :=
        (div_le_iff₀ wp).2 (by linarith only [high])
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have bsq : (p x / w x - f x) ^ 2 ≤ (L * h) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bias 2
    have varBound : p x * (1 - p x) / ((n : ℝ) * (w x) ^ 2) ≤ B / ((n : ℝ) * h) := by
      calc
        _ ≤ B * w x / ((n : ℝ) * (w x) ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith only [cap, sq_nonneg (p x)]) (by positivity)
        _ = B / ((n : ℝ) * w x) := by field_simp [wp.ne', npos.ne']
        _ ≤ _ := div_le_div_of_nonneg_left ((hb x hx).1.trans (hb x hx).2)
          (mul_pos npos hh) (mul_le_mul_of_nonneg_left width npos.le)
    have e := hit_moments hn μ (W x) measurableSet_Icc (w x) (f x) wp
    dsimp only at e
    rw [prob] at e
    exact ⟨e.1, e.2.1, e.2.2, e.2.2.trans_le (add_le_add bsq varBound)⟩
  refine ⟨fun x hx => ⟨(point x hx).2.1, (point x hx).2.2.1⟩, ?_⟩
  have measHit (i : Fin n) :
      Measurable (fun u : (Fin n → ℝ) × ℝ =>
        (W u.2).indicator (fun _ => (1 : ℝ)) (u.1 i)) := by
    have m : MeasurableSet {u : (Fin n → ℝ) × ℝ | u.1 i ∈ W u.2} := by
      change MeasurableSet
        ({u : (Fin n → ℝ) × ℝ | max 0 (u.2 - h) ≤ u.1 i} ∩
          {u : (Fin n → ℝ) × ℝ | u.1 i ≤ min 1 (u.2 + h)})
      exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
        (measurableSet_le (by fun_prop) (by fun_prop))
    exact Measurable.ite m measurable_const measurable_const
  have joint : Measurable (Function.uncurry (fun (z : Fin n → ℝ) (x : ℝ) =>
      ENNReal.ofReal ((est x z - f x) ^ 2))) := by
    have msum := Finset.measurable_sum univ fun i _ => measHit i
    have mw : Measurable (fun u : (Fin n → ℝ) × ℝ => (w u.2)⁻¹) := by
      dsimp only [w]; fun_prop
    exact (((mw.mul (msum.div_const (n : ℝ))).sub (hf.measurable.comp measurable_snd)).pow_const
      2).ennreal_ofReal
  rw [lintegral_lintegral_swap joint.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((L * h) ^ 2 + B / ((n : ℝ) * h)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
      have e := point x hx
      have ii : Integrable (fun z => (est x z - f x) ^ 2) P :=
        (e.1.sub (memLp_const (f x))).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal e.2.2.2
    _ = _ := by simp [Real.volume_Icc]

end InformationTheory
