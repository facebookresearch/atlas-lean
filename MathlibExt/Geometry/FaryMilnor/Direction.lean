/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Crofton
public import MathlibExt.Geometry.FaryMilnor.Birth

/-!
# A direction with a single maximum

A smooth knot of total curvature at most `4π` has a unit direction in which its height is
nonconstant with exactly one strict local maximum per period.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

variable {r : ℝ → Space}

/-- The height of a smooth knot in any direction is real-analytic on `ℝ`. -/
theorem analyticOnNhd_height (hr : IsSmoothKnot r) (v : Space) :
    AnalyticOnNhd ℝ (height r v) univ := by
  have hA : AnalyticOnNhd ℝ r univ := hr.smooth.analyticOnNhd
  intro t _
  have := ((innerSL ℝ v).analyticAt (r t)).comp (hA t (mem_univ t))
  change AnalyticAt ℝ (fun x => inner ℝ v (r x)) t
  simpa [Function.comp_def] using this

/-- The height of a smooth knot is `2π`-periodic. -/
theorem periodic_height (hr : IsSmoothKnot r) (v : Space) :
    Function.Periodic (height r v) period := fun t => by
  simp only [height, hr.periodic t]

private theorem period_pos : 0 < period := by
  unfold period; positivity

/-- If the height of a smooth knot in the direction `v` is nonconstant, it has a strict local
maximum in `[0, 2π)`: its maximum over a period is attained, and it is strict because the height is
real-analytic. -/
theorem one_le_maxCount (hr : IsSmoothKnot r) {v : Space}
    (hnc : ∃ t, height r v t ≠ height r v 0) : 1 ≤ maxCount r v := by
  have hcont : Continuous (height r v) := (analyticOnNhd_height hr v).continuous
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := period)).exists_isMaxOn
    (nonempty_Icc.2 period_pos.le) hcont.continuousOn
  obtain ⟨t', ht'mem, ht'eq⟩ := (periodic_height hr v).exists_mem_Ico₀ period_pos t₀
  have hmax : ∀ s, height r v s ≤ height r v t' := by
    intro s
    obtain ⟨s', hs'mem, hs'eq⟩ := (periodic_height hr v).exists_mem_Ico₀ period_pos s
    rw [hs'eq, ← ht'eq]
    exact ht₀ (Ico_subset_Icc_self hs'mem)
  have hstrict : IsStrictLocalMaxAt (height r v) t' := by
    by_contra hns
    have hfreq : ∃ᶠ s in 𝓝[≠] t', height r v s = (fun _ => height r v t') s := by
      refine (Filter.not_eventually.1 hns).mono fun s hs => ?_
      exact le_antisymm (hmax s) (not_lt.1 hs)
    have hconst := (analyticOnNhd_height hr v).eq_of_frequently_eq
      (analyticOnNhd_const (v := height r v t')) hfreq
    obtain ⟨t, ht⟩ := hnc
    exact ht (by rw [hconst])
  rw [maxCount, Set.one_le_encard_iff_nonempty]
  exact ⟨t', ht'mem, hstrict⟩

/-- The unit directions in which a smooth knot has constant height form a null set: they are
orthogonal to the chord `r 1 - r 0 ≠ 0`, and the great circle orthogonal to a nonzero vector is
null (the sphere minus two open hemispheres of area `2π`). -/
theorem sphereMeasure_constant_height_null (hr : IsSmoothKnot r) :
    sphereMeasure {v : Metric.sphere (0 : Space) 1 |
      ∀ t, height r (v : Space) t = height r (v : Space) 0} = 0 := by
  have h1 : (1 : ℝ) ∈ Ico 0 period := ⟨zero_le_one, by unfold period; linarith [Real.pi_gt_three]⟩
  have h0 : (0 : ℝ) ∈ Ico 0 period := ⟨le_rfl, period_pos⟩
  have hne : r 1 - r 0 ≠ 0 := sub_ne_zero.2 fun h => one_ne_zero (hr.injective_on_period h1 h0 h)
  set a : Space := ‖r 1 - r 0‖⁻¹ • (r 1 - r 0) with ha
  have ha1 : ‖a‖ = 1 := by
    rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha1]; exact one_ne_zero)
  set C := {v : Metric.sphere (0 : Space) 1 | inner ℝ (v : Space) a = 0}
  set P := {v : Metric.sphere (0 : Space) 1 | 0 < inner ℝ (v : Space) a}
  set N := {v : Metric.sphere (0 : Space) 1 | 0 < inner ℝ (v : Space) (-a)}
  have hP : sphereMeasure P = ENNReal.ofReal (2 * π) := by
    have := sphereMeasure_lune ha1 (by rwa [norm_neg])
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self ha0, sub_zero]
      at this
    rw [← this]
    congr 1
    ext v
    simp only [P, mem_ofPred_eq, inner_neg_right, neg_nonpos, iff_self_and]
    exact fun h => h.le
  have hN : sphereMeasure N = ENNReal.ofReal (2 * π) := by
    have := sphereMeasure_lune (a := -a) (b := a) (by rwa [norm_neg]) ha1
    rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_self ha0, sub_zero]
      at this
    rw [← this]
    congr 1
    ext v
    simp only [N, mem_ofPred_eq, inner_neg_right, iff_self_and]
    intro h
    linarith
  have hcont : Continuous fun v : Metric.sphere (0 : Space) 1 => inner ℝ (v : Space) a :=
    continuous_subtype_val.inner continuous_const
  have hPm : MeasurableSet P := (isOpen_lt continuous_const hcont).measurableSet
  have hNm : MeasurableSet N := by
    have : Continuous fun v : Metric.sphere (0 : Space) 1 => inner ℝ (v : Space) (-a) :=
      continuous_subtype_val.inner continuous_const
    exact (isOpen_lt continuous_const this).measurableSet
  have hCm : MeasurableSet C := (isClosed_eq hcont continuous_const).measurableSet
  have hunion : P ∪ N ∪ C = univ := by
    ext v
    simp only [P, N, C, mem_union, mem_ofPred_eq, inner_neg_right, mem_univ, iff_true]
    rcases lt_trichotomy (inner ℝ (v : Space) a) 0 with h | h | h
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdPN : Disjoint P N := by
    rw [Set.disjoint_left]
    intro v hv hv'
    simp only [P, N, mem_ofPred_eq, inner_neg_right] at hv hv'
    linarith
  have hdC : Disjoint (P ∪ N) C := by
    rw [Set.disjoint_left]
    intro v hv hv'
    simp only [P, N, C, mem_union, mem_ofPred_eq, inner_neg_right] at hv hv'
    rcases hv with hv | hv <;> linarith
  have htot : sphereMeasure univ = ENNReal.ofReal (2 * π) + ENNReal.ofReal (2 * π) +
      sphereMeasure C := by
    rw [← hunion, measure_union hdC hCm, measure_union hdPN hNm, hP, hN]
  have hC : sphereMeasure C = 0 := by
    rw [sphereMeasure_univ, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show 2 * π + 2 * π = 4 * π by ring] at htot
    have hfin : ENNReal.ofReal (4 * π) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.add_right_inj hfin).1 (by rw [add_zero]; exact htot.symm)
  refine measure_mono_null ?_ hC
  intro v hv
  have := hv 1
  simp only [height] at this
  simp only [C, mem_ofPred_eq, ha, inner_smul_right, inner_sub_right, this, sub_self, mul_zero]

/-- A smooth knot of total curvature at most `4π` has a unit direction in which its height is
nonconstant and has exactly one strict local maximum in `[0, 2π)`. -/
theorem exists_maxCount_eq_one {r : ℝ → Space} (hr : IsSmoothKnot r)
    (hK : totalCurvature r ≤ 4 * π) :
    ∃ v : Space, ‖v‖ = 1 ∧ (∃ t, height r v t ≠ height r v 0) ∧ maxCount r v = 1 := by
  by_contra hcon
  have h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) →
      2 ≤ maxCount r v := by
    intro v hv hnc
    have h1 := one_le_maxCount hr hnc
    have hne : maxCount r v ≠ 1 := fun h => hcon ⟨v, hv, hnc, h⟩
    have hlt : 1 < maxCount r v := lt_of_le_of_ne h1 (Ne.symm hne)
    exact Order.add_one_le_of_lt hlt
  obtain ⟨U, hUo, hUne, hU3⟩ := exists_isOpen_three_le_maxCount hr h2
  set f : Metric.sphere (0 : Space) 1 → ℝ≥0∞ := fun v => 2 + U.indicator 1 v with hf
  have hae : ∀ᵐ v ∂sphereMeasure, f v ≤ (maxCount r (v : Space) : ℝ≥0∞) := by
    refine measure_mono_null ?_ (sphereMeasure_constant_height_null hr)
    intro v hv
    change ∀ t, height r (v : Space) t = height r (v : Space) 0
    by_contra hnc
    push Not at hnc
    obtain ⟨t, ht⟩ := hnc
    have hv1 : ‖(v : Space)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    apply hv
    change 2 + U.indicator 1 v ≤ (maxCount r (v : Space) : ℝ≥0∞)
    by_cases hvU : v ∈ U
    · rw [Set.indicator_of_mem hvU, Pi.one_apply]
      have : ((3 : ℕ∞) : ℝ≥0∞) ≤ (maxCount r (v : Space) : ℝ≥0∞) := by
        exact_mod_cast hU3 v hvU
      calc (2 : ℝ≥0∞) + 1 = ((3 : ℕ∞) : ℝ≥0∞) := by norm_num
        _ ≤ _ := this
    · rw [Set.indicator_of_notMem hvU, add_zero]
      have : ((2 : ℕ∞) : ℝ≥0∞) ≤ (maxCount r (v : Space) : ℝ≥0∞) := by
        exact_mod_cast h2 v hv1 ⟨t, ht⟩
      simpa using this
  have hlow : ∫⁻ v, f v ∂sphereMeasure = 2 * ENNReal.ofReal (4 * π) + sphereMeasure U := by
    rw [hf, lintegral_add_left measurable_const, lintegral_const, sphereMeasure_univ,
      lintegral_indicator_one hUo.measurableSet]
  have hup := lintegral_maxCount_le hr
  have hTC : ENNReal.ofReal (2 * totalCurvature r) ≤ 2 * ENNReal.ofReal (4 * π) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hle : 2 * ENNReal.ofReal (4 * π) + sphereMeasure U ≤ 2 * ENNReal.ofReal (4 * π) :=
    hlow ▸ (lintegral_mono_ae hae).trans (hup.trans hTC)
  have hpos := sphereMeasure_pos_of_isOpen hUo hUne
  have hfin : 2 * ENNReal.ofReal (4 * π) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  exact absurd hle (not_le.2 (ENNReal.lt_add_right hfin hpos.ne'))

end MathlibExt.Geometry.FaryMilnor
