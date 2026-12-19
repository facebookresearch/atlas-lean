/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! # Lipschitz constants for integrals of translated kernels -/

public section

open MeasureTheory Filter Set
open scoped Topology Interval NNReal

namespace intervalIntegral

private lemma kernel_increment {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (x y t : ℝ) : ‖g (t - x) - g (t - y)‖ ≤ K * dist x y := by
  rw [← dist_eq_norm]
  simpa only [dist_sub_left] using hg.dist_le_mul (t - x) (t - y)

/-- **Lipschitz bound for a weighted integral of translates.** Let $a\le b$ be real numbers,
$f$ a real, interval-integrable weight on $[a,b]$, and $g:\mathbb R\to\mathbb R$ a
$K$-Lipschitz function. Then $x\mapsto\int_a^b g(t-x)f(t)\,dt$ is Lipschitz on the line
with constant $K\int_a^b |f(t)|\,dt$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.2, Exercise 5.2.17, p. 199, for a continuous weight, without the numerical bound.
The interval-integrable hypothesis and the stated constant are derived here. -/
theorem lipschitzWith_integral_translated_kernel {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {K : ℝ≥0} (hg : LipschitzWith K g) :
    LipschitzWith (K * (∫ t in a..b, |f t|).toNNReal) (fun x => ∫ t in a..b, g (t - x) * f t) := by
  have hi (x : ℝ) : IntervalIntegrable (fun t => g (t - x) * f t) volume a b :=
    hf.continuousOn_mul (hg.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  have hmass := integral_nonneg (μ := volume) hab (fun t _ => abs_nonneg (f t))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← integral_sub (hi x) (hi y), NNReal.coe_mul, Real.coe_toNNReal _ hmass]
  refine (norm_integral_le_integral_norm hab).trans ?_
  calc
    _ ≤ ∫ t in a..b, ((K : ℝ) * dist x y) * |f t| := by
      apply integral_mono_on hab ((hi x).sub (hi y)).norm (hf.abs.const_mul _)
      intro t _
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (f t)]
      exact mul_le_mul_of_nonneg_right (kernel_increment hg x y t) (abs_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

-- The primitive of a measurable two-valued sign has Lipschitz constant one. Its slope
-- agrees locally with the sign wherever the continuous weight is nonzero.
private lemma sign_primitive {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧ ∀ t, f t ≠ 0 →
      HasDerivAt g (if 0 < f t then (1 : ℝ) else -1) t := by
  let s (t : ℝ) : ℝ := if 0 < f t then 1 else -1
  have hs : Measurable s := Measurable.ite (measurableSet_lt measurable_const hf.measurable)
    measurable_const measurable_const
  have hn (t : ℝ) : ‖s t‖ = 1 := by dsimp [s]; split <;> simp
  have hi (a b : ℝ) : IntervalIntegrable s volume a b := by
    rw [intervalIntegrable_iff]
    have h1 := (intervalIntegrable_iff.mp (intervalIntegrable_const (μ := volume)
      (a := a) (b := b) (c := (1 : ℝ))))
    exact Integrable.mono h1 hs.aestronglyMeasurable
      (Eventually.of_forall fun t => by simp only [hn, norm_one, le_refl])
  refine ⟨fun x => ∫ t in 0..x, s t, LipschitzWith.of_dist_le_mul (fun x y => ?_), ?_⟩
  · have he := integral_add_adjacent_intervals (hi 0 y) (hi y x)
    have he' : (∫ t in 0..x, s t) - (∫ t in 0..y, s t) = ∫ t in y..x, s t := by
      linarith only [he]
    rw [Real.dist_eq, NNReal.coe_one, one_mul, he']
    simpa only [Real.norm_eq_abs, one_mul, Real.dist_eq] using
      (norm_integral_le_of_norm_le_const (C := 1) (fun t _ => (hn t).le) (a := y) (b := x))
  · intro t ht
    have hc : ContinuousAt s t := by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · apply (continuousAt_const (y := (-1 : ℝ))).congr
        filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hneg] with u hu
        simp [s, not_lt_of_ge hu.le]
      · apply (continuousAt_const (y := (1 : ℝ))).congr
        filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hpos] with u hu
        simp [s, hu]
    exact integral_hasDerivAt_right (hi 0 t) hs.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- **Optimal uniform Lipschitz constant for translated kernels.** Let $a\le b$ be real and
$f$ a real weight continuous on $[a,b]$. A nonnegative constant $C$ works for every
$1$-Lipschitz kernel $g:\mathbb R\to\mathbb R$ in $x\mapsto\int_a^b g(t-x)f(t)\,dt$ exactly when
$\int_a^b |f(t)|\,dt\le C$. The weight need not have constant sign.

Source: proved here. This sharpens Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.2, Exercise 5.2.17, p. 199, which asks for Lipschitz continuity, not the best constant. -/
theorem integral_translated_kernel_bound_iff {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Icc a b)) (C : ℝ≥0) :
    (∀ g : ℝ → ℝ, LipschitzWith 1 g →
      LipschitzWith C (fun x => ∫ t in a..b, g (t - x) * f t)) ↔ (∫ t in a..b, |f t|) ≤ C := by
  wlog hf : Continuous f generalizing f
  · let F (t : ℝ) := f (projIcc a b hab t)
    have hF : Continuous F := hfc.domRestrict.comp continuous_projIcc
    have he {t : ℝ} (ht : t ∈ [[a, b]]) : F t = f t := by
      simp only [F, projIcc_of_mem hab (uIcc_of_le hab ▸ ht : t ∈ Icc a b)]
    have hm : (∫ t in a..b, |F t|) = ∫ t in a..b, |f t| :=
      integral_congr fun t ht => congrArg abs (he ht)
    have hk (g : ℝ → ℝ) (x : ℝ) : (∫ t in a..b, g (t - x) * F t) =
        ∫ t in a..b, g (t - x) * f t := integral_congr fun t ht => by rw [he ht]
    simpa only [hk, hm] using this hF.continuousOn hF
  constructor
  · intro h
    obtain ⟨g, hg, hd⟩ := sign_primitive hf
    have hx (x : ℝ) : Continuous fun u : ℝ => g (u - x) * f u :=
      (hg.continuous.comp (continuous_id.sub continuous_const)).mul hf
    have hdif (t : ℝ) : HasDerivAt (fun x : ℝ => g (t - x) * f t) (-|f t|) 0 := by
      by_cases h0 : f t = 0
      · simp [h0, hasDerivAt_const]
      have hh := ((by simpa only [sub_zero] using hd t h0 :
        HasDerivAt g (if 0 < f t then 1 else -1) (t - 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_sub t)).mul_const (f t)
      rcases lt_or_gt_of_ne h0 with ht | ht <;>
        simpa [not_lt_of_ge, ht, ht.le, abs_of_neg, abs_of_pos] using hh
    have hLip (t : ℝ) : LipschitzWith (Real.nnabs |f t|) (fun x => g (t - x) * f t) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, ← sub_mul, norm_mul, Real.coe_nnabs, abs_abs, Real.norm_eq_abs (f t),
        mul_comm |f t|]
      exact mul_le_mul_of_nonneg_right (by simpa using kernel_increment hg x y t) (abs_nonneg _)
    have hg' := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (a := a) (b := b)
      (F := fun x t : ℝ => g (t - x) * f t) (F' := fun t => -|f t|) (x₀ := 0)
      (bound := fun t => |f t|) (s := univ) univ_mem
      (Eventually.of_forall fun x => (hx x).aestronglyMeasurable)
      ((hx 0).intervalIntegrable _ _) (hf.abs.neg.aestronglyMeasurable)
      (Eventually.of_forall fun t _ => (hLip t).lipschitzOnWith) (hf.abs.intervalIntegrable _ _)
      (Eventually.of_forall fun t _ => hdif t)).2
    have hh := norm_deriv_le_of_lipschitz (x₀ := 0) (h g hg)
    rw [hg'.deriv, integral_neg, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hab fun _ _ => abs_nonneg _)] at hh
    exact hh
  · intro h g hg
    apply (lipschitzWith_integral_translated_kernel hab (hf.intervalIntegrable _ _) hg).weaken
    simpa only [one_mul] using (Real.toNNReal_le_iff_le_coe.mpr h)

end intervalIntegral
