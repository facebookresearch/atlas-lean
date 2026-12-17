/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.LeCamFirstLemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Singular contamination and escaping likelihood ratios

On the genuinely varying spaces `Fin (n + 2)`, mix a point mass at zero with a mass of
`1/(n+2)` at the last point. The mixture is contiguous to the point mass even though it
is not absolutely continuous in any row. In the other experiment the alternative is the
point mass at the rare point: each likelihood ratio has mean one, but its weak limit is
zero and contiguity fails.
-/
namespace MathlibExtTest.Probability.Statistics.LeCamFirstLemma

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction
open MathlibExt.Probability.Statistics.Contiguity (IsContiguous)
open WantedExt.Probability.LeCamFirstLemmaWanted (leCam_first_lemma)

noncomputable section

private abbrev Row (n : ℕ) := Fin (n + 2)

private def last (n : ℕ) : Row n := Fin.last (n + 1)

private def δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma delta_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

private lemma delta_lt (n : ℕ) : δ n < 1 := by
  unfold δ
  rw [div_lt_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma delta_lim : Tendsto δ atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1

private lemma distinct (n : ℕ) : (0 : Row n) ≠ last n := (Fin.last_pos (n := n)).ne

private abbrev base (n : ℕ) : Measure (Row n) := Measure.dirac 0

private abbrev spike (n : ℕ) : Measure (Row n) := Measure.dirac (last n)

private def mix (n : ℕ) : Measure (Row n) :=
    ENNReal.ofReal (1 - δ n) • base n + ENNReal.ofReal (δ n) • spike n

private instance (n : ℕ) : IsProbabilityMeasure (mix n) where
  measure_univ := by
    simp only [mix, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (delta_lt n).le) (delta_pos n).le, sub_add_cancel,
      ENNReal.ofReal_one]

private lemma nonac (n : ℕ) : ¬ mix n ≪ base n := by
  intro h
  have zero : base n {last n} = 0 := by simp [distinct n]
  have bad := h zero
  simp [mix, distinct n, (delta_pos n).not_ge] at bad

private lemma small (n : ℕ) (s : Set (Row n)) : mix n s ≤ base n s + ENNReal.ofReal (δ n) := by
  simp only [mix, add_apply, smul_apply, smul_eq_mul]
  have h : ENNReal.ofReal (1 - δ n) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (sub_le_self 1 (delta_pos n).le)
  exact add_le_add (mul_le_of_le_one_left zero_le h) (mul_le_of_le_one_right zero_le prob_le_one)

example : (∀ n, ¬ mix n ≪ base n) ∧ IsContiguous (fun n ↦
    (mix n).map (Sigma.mk n)) (fun n ↦ (base n).map (Sigma.mk n)) := by
  refine ⟨nonac, (leCam_first_lemma base mix).1.mpr ?_⟩
  intro A _ h
  have lim := h.add (ENNReal.tendsto_ofReal delta_lim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n ↦ zero_le) (fun n ↦
    small n (A n))
  simpa using lim

private lemma spike_ac (n : ℕ) : spike n ≪ mix n := by
  intro A h
  simp only [mix, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at h
  exact h.2.resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (delta_pos n))

private def L (n : ℕ) (x : Row n) : ℝ≥0 := ((spike n).rnDeriv (mix n) x).toNNReal

private lemma ratio_zero (n : ℕ) : L n 0 = 0 := by
  have h := Measure.setLIntegral_rnDeriv' (spike_ac n) (measurableSet_singleton (0 : Row n))
  rw [lintegral_singleton] at h
  have h0 : spike n {0} = 0 := by simp [(distinct n).symm]
  have pos : mix n {0} ≠ 0 := by
    simp [mix, (distinct n).symm, ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (delta_lt n))]
  rw [h0, mul_eq_zero] at h; unfold L; rw [h.resolve_right pos]; rfl

private lemma integrate_mix (n : ℕ) (f : Row n → ℝ) : ∫ x,
    f x ∂mix n = (1 - δ n) * f 0 + δ n * f (last n) := by
  unfold mix
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (delta_lt n).le),
      ENNReal.toReal_ofReal (delta_pos n).le]; rfl
  all_goals exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

private lemma rare_limit : TendstoInDistribution L atTop id mix (Measure.dirac (0 : ℝ≥0)) := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun n ↦
    Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable).mpr
  intro g
  rw [integral_dirac]
  simp_rw [integrate_mix, ratio_zero]
  change Tendsto (fun n ↦ (1 - δ n) * g 0 + δ n * g (L n (last n))) atTop (𝓝 (g 0))
  have first := ((tendsto_const_nhds (x := (1 : ℝ))).sub delta_lim).mul_const (g 0)
  have second : Tendsto (fun n ↦ δ n * g (L n (last n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) _
      (show Tendsto (fun n ↦ δ n * ‖g‖) atTop (𝓝 0) by simpa using delta_lim.mul_const ‖g‖)
    intro n
    rw [norm_mul, Real.norm_of_nonneg (delta_pos n).le]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (delta_pos n).le
  simpa using (show Tendsto _ _ (𝓝 ((1 - 0) * g 0 + 0)) from first.add second)

example : (∀ n, ∫⁻ x, (L n x : ℝ≥0∞) ∂mix n = 1) ∧
    ¬ IsContiguous (fun n ↦ (spike n).map (Sigma.mk n)) (fun n ↦ (mix n).map (Sigma.mk n)) := by
  constructor
  · intro n; calc
      _ = ∫⁻ x, (spike n).rnDeriv (mix n) x ∂mix n := lintegral_congr_ae (((spike n).rnDeriv_lt_top
        (mix n)).mono fun x hx ↦ ENNReal.coe_toNNReal hx.ne)
      _ = 1 := (Measure.lintegral_rnDeriv (spike_ac n)).trans (measure_univ (μ := spike n))
  · let ν : ProbabilityMeasure ℝ≥0 := ⟨Measure.dirac 0, inferInstance⟩
    have e := (leCam_first_lemma mix spike).2.2.2.2 ν rare_limit
    intro h
    have bad := e.mp h
    change ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂Measure.dirac 0 = 1 at bad
    simp at bad
-- Under the spike alternative the reverse likelihood ratio is exactly the rare-point mass.
-- Its limiting law puts all its mass at zero, so it also witnesses failure of positivity.
private lemma reverse_at_last (n : ℕ) :
    (mix n).rnDeriv (spike n) (last n) = ENNReal.ofReal (δ n) := by
  have mass := Measure.setLIntegral_rnDeriv' (spike_ac n) (measurableSet_singleton (last n))
  rw [lintegral_singleton] at mass
  have rare : mix n {last n} = ENNReal.ofReal (δ n) := by simp [mix, distinct n]
  rw [rare, show spike n {last n} = 1 by simp] at mass
  have h := Measure.inv_rnDeriv (spike_ac n)
  change ∀ᵐ x ∂Measure.dirac (last n), ((spike n).rnDeriv (mix n) x)⁻¹ =
    (mix n).rnDeriv (spike n) x at h
  rw [ae_dirac_eq] at h
  rw [← Filter.eventually_pure.mp h]
  let a := (spike n).rnDeriv (mix n) (last n)
  have ident : a = 1 / ENNReal.ofReal (δ n) :=
    (ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr (delta_pos n)) ENNReal.ofReal_ne_top).mpr
    (by rw [mul_comm]; exact mass)
  change a⁻¹ = _; rw [ident, one_div, inv_inv]

example : TendstoInDistribution (fun n (x : Row n) ↦ ((mix n).rnDeriv (spike n) x).toNNReal)
    atTop id spike (Measure.dirac (0 : ℝ≥0)) := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ Measurable.of_discrete.aemeasurable) measurable_id.aemeasurable).mpr
  intro g
  simp only [spike, integral_dirac, id_eq]
  have lim : Tendsto (fun n ↦ (ENNReal.ofReal (δ n)).toNNReal) atTop (𝓝 0) := by
    change Tendsto (Real.toNNReal ∘ δ) atTop (𝓝 0)
    simpa only [Real.toNNReal_zero] using
      (continuous_real_toNNReal.continuousAt.tendsto.comp delta_lim)
  change Tendsto (fun n ↦ g (((mix n).rnDeriv (spike n) (last n)).toNNReal)) atTop (𝓝 (g 0))
  simp_rw [reverse_at_last]; exact g.continuous.continuousAt.tendsto.comp lim

end
end MathlibExtTest.Probability.Statistics.LeCamFirstLemma
