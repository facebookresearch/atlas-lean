/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Positive virtual mass of a concave revenue curve

Let `r` be continuous and concave on `[0, 1]` and let `q*` maximize it there; a maximizer exists
by continuity. Write `Φ = ∂₊r(U)` for `U` uniform on `(0, 1]`, so `Φ` has law `virtualLaw r`.

* `integral_max_rightSlope`: `max(∂₊r, 0)` is integrable on `(0, 1]` and
  `∫_{(0, 1]} max(∂₊r(u), 0) du = r(q*) - r(0)`, even when `∂₊r` is unbounded near `0`.
* `add_integral_virtualLaw_real_Ici_eq`: `r(0) + ∫_{(0, ∞)} Pr[Φ ≥ x] dx = r(q*)`.
* `integrableOn_virtualLaw_real_Ici`: `x ↦ Pr[Φ ≥ x]` is integrable on `(0, ∞)`.

The endpoint `r(0)` enters the integral identity with either sign. When `0 ≤ r(0)`, the revenue
from posting a price tends to `r(0)` as the price grows (`tendsto_mul_valueLaw_real_Ici`).
This price-limit interpretation need not hold for a negative endpoint. If `q* = 0`, the integral
of the positive virtual tail is zero. The identity requires no density or atomlessness: an atom
changes `Pr[Φ ≥ x]` relative to `Pr[Φ > x]` only at its own value.

Source: Main Lemma 4 (Virtual Value) of Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight
approximation ratio of anonymous pricing", STOC 2019, arXiv:1811.00763 (Appendix A), in the case
`p = 0`: `r_i(0) + ∫_0^∞ (1 - D_i(x)) dx = r_i(q_i)`. Here `1 - D(x) = Pr[Φ ≥ x]`, with
`D(x) = Pr[Φ < x]` as in `virtualLaw_real_Iio`. The case `p > 0` is not proved here. -/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- A concave function has a right derivative at interior points. -/
private lemma hasDerivWithinAt_rightSlope (hr : ConcaveOn ℝ (Icc 0 1) r) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt r (rightSlope r u) (Ioi u) u := by
  have hi : u ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hu
  have h := hr.neg.differentiableWithinAt_Ioi_of_mem_interior hi
  have h' : DifferentiableWithinAt ℝ r (Ioi u) u := by simpa using h.neg
  exact h'.hasDerivWithinAt

private lemma rightSlope_le_leftDeriv (hr : ConcaveOn ℝ (Icc 0 1) r) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : rightSlope r u ≤ derivWithin r (Iio u) u := by
  have hi : u ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hu
  have h := hr.neg.leftDeriv_le_rightDeriv_of_mem_interior hi
  simp only [derivWithin.neg] at h
  unfold rightSlope; linarith

/-- For a concave `r` on `[0, 1]` with a maximizer `q` there, `∂₊r(u) ≥ 0` for `0 < u < q`. -/
lemma rightSlope_nonneg_of_lt (hr : ConcaveOn ℝ (Icc 0 1) r) {q u : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) (hu0 : 0 < u) (huq : u < q) : 0 ≤ rightSlope r u := by
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, lt_of_lt_of_le huq hq.2⟩
  have hs := hr.slope_le_of_hasDerivWithinAt_Ioi ⟨hu0.le, hu.2.le⟩ hq huq
    (hasDerivWithinAt_rightSlope hr hu)
  have : 0 ≤ slope r u q := by
    rw [slope_def_field]
    exact div_nonneg (by linarith [hmax u ⟨hu0.le, hu.2.le⟩]) (by linarith)
  linarith

/-- For a concave `r` on `[0, 1]` with a maximizer `q` there, `∂₊r(u) ≤ 0` for `q < u < 1`. -/
lemma rightSlope_nonpos_of_gt (hr : ConcaveOn ℝ (Icc 0 1) r) {q u : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) (hqu : q < u) (hu1 : u < 1) : rightSlope r u ≤ 0 := by
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hq.1 hqu, hu1⟩
  have hi : u ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hu
  have hl := hr.neg.differentiableWithinAt_Iio_of_mem_interior hi
  have hl' : DifferentiableWithinAt ℝ r (Iio u) u := by simpa using hl.neg
  have hs := hr.leftDeriv_le_slope hq ⟨hu.1.le, hu1.le⟩ hqu hl'
  have : slope r q u ≤ 0 := by
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax u ⟨hu.1.le, hu1.le⟩]) (by linarith)
  linarith [rightSlope_le_leftDeriv hr hu]

/-- For a continuous concave `r` on `[0, 1]` with a maximizer `q` there, `max(∂₊r, 0)` is
integrable on `(0, 1]` and its integral is `r(q) - r(0)`. -/
theorem integral_max_rightSlope (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) :
    IntegrableOn (fun u => max (rightSlope r u) 0) (Ioc 0 1) ∧
      ∫ u in Ioc 0 1, max (rightSlope r u) 0 = r q - r 0 := by
  have hderiv : ∀ x ∈ Ioo 0 q, HasDerivWithinAt r (rightSlope r x) (Ioi x) x :=
    fun x hx => hasDerivWithinAt_rightSlope hr ⟨hx.1, lt_of_lt_of_le hx.2 hq.2⟩
  have hpos : ∀ x ∈ Ioo 0 q, 0 ≤ rightSlope r x :=
    fun x hx => rightSlope_nonneg_of_lt hr hq hmax hx.1 hx.2
  have hcq : ContinuousOn r (Icc 0 q) := hc.mono (Icc_subset_Icc le_rfl hq.2)
  have hint : IntegrableOn (rightSlope r) (Ioc 0 q) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg hcq hderiv hpos
  have hftc : ∫ u in (0 : ℝ)..q, rightSlope r u = r q - r 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hq.1 hcq hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1).mpr hint)
  -- the integrand on the two pieces
  have heq1 : EqOn (fun u => max (rightSlope r u) 0) (rightSlope r) (Ioo 0 q) :=
    fun u hu => max_eq_left (hpos u hu)
  have heq2 : EqOn (fun u => max (rightSlope r u) 0) (fun _ => (0 : ℝ)) (Ioo q 1) :=
    fun u hu => max_eq_right (rightSlope_nonpos_of_gt hr hq hmax hu.1 hu.2)
  have hint1 : IntegrableOn (fun u => max (rightSlope r u) 0) (Ioc 0 q) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint ⊢
    exact hint.congr_fun heq1.symm measurableSet_Ioo
  have hint2 : IntegrableOn (fun u => max (rightSlope r u) 0) (Ioc q 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_zero).congr_fun heq2.symm measurableSet_Ioo
  have hunion : Ioc (0 : ℝ) 1 = Ioc 0 q ∪ Ioc q 1 := (Ioc_union_Ioc_eq_Ioc hq.1 hq.2).symm
  refine ⟨by rw [hunion]; exact hint1.union hint2, ?_⟩
  have e1 : ∫ u in Ioc 0 q, max (rightSlope r u) 0 = ∫ u in Ioc 0 q, rightSlope r u := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo heq1
  have e2 : ∫ u in Ioc q 1, max (rightSlope r u) 0 = 0 := by
    rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo heq2, integral_zero]
  rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
    e1, e2, add_zero, ← intervalIntegral.integral_of_le hq.1, hftc]

/-- For a continuous concave `r` on `[0, 1]` with a maximizer `q` there,
`r(0) + ∫_{(0, ∞)} Pr[Φ ≥ x] dx = r(q)` with `Φ ~ virtualLaw r`. This is the case `p = 0` of Main
Lemma 4 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763. -/
theorem add_integral_virtualLaw_real_Ici_eq (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q) :
    r 0 + ∫ x in Ioi 0, (virtualLaw r).real (Ici x) = r q := by
  obtain ⟨hint, hval⟩ := integral_max_rightSlope hr hc hq hmax
  have hmeas : AEMeasurable (rightSlope r) quantileLaw :=
    (measurable_derivWithin_Ioi r).aemeasurable
  have hfm : AEStronglyMeasurable (fun y : ℝ => max y 0) (virtualLaw r) :=
    (continuous_id.max continuous_const).aestronglyMeasurable
  have hint' : Integrable (fun y : ℝ => max y 0) (virtualLaw r) := by
    rw [virtualLaw, integrable_map_measure hfm hmeas]
    exact hint
  have hlayer := hint'.integral_eq_integral_meas_le (Eventually.of_forall fun y => le_max_right y 0)
  have hmap : ∫ y, max y 0 ∂virtualLaw r = ∫ u in Ioc 0 1, max (rightSlope r u) 0 := by
    rw [virtualLaw, integral_map hmeas hfm]; rfl
  have hset : ∫ t in Ioi (0 : ℝ), (virtualLaw r).real {y | t ≤ max y 0} =
      ∫ x in Ioi 0, (virtualLaw r).real (Ici x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    congr 1
    ext y
    simp only [mem_ofPred_eq, mem_Ici, le_max_iff]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl
  rw [← hset, ← hlayer, hmap, hval]; ring

/-- A maximizer exists for a continuous curve on `[0, 1]`. -/
private lemma exists_maximizer (hc : ContinuousOn r (Icc 0 1)) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r q := by
  obtain ⟨q, hq, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  exact ⟨q, hq, fun x hx => h hx⟩

/-- For a continuous concave `r` on `[0, 1]`, `x ↦ Pr[Φ ≥ x]` with `Φ ~ virtualLaw r` is
integrable on `(0, ∞)`. -/
theorem integrableOn_virtualLaw_real_Ici (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) :
    IntegrableOn (fun x => (virtualLaw r).real (Ici x)) (Ioi 0) := by
  obtain ⟨q, hq, hmax⟩ := exists_maximizer hc
  obtain ⟨hint, -⟩ := integral_max_rightSlope hr hc hq hmax
  have hmeas : AEMeasurable (rightSlope r) quantileLaw :=
    (measurable_derivWithin_Ioi r).aemeasurable
  have hfm : AEStronglyMeasurable (fun y : ℝ => max y 0) (virtualLaw r) :=
    (continuous_id.max continuous_const).aestronglyMeasurable
  have hint' : Integrable (fun y : ℝ => max y 0) (virtualLaw r) := by
    rw [virtualLaw, integrable_map_measure hfm hmeas]
    exact hint
  have key := lintegral_eq_lintegral_meas_le (virtualLaw r)
    (Eventually.of_forall fun y => le_max_right y 0) hint'.aemeasurable
  have hanti : Antitone fun x => (virtualLaw r).real (Ici x) :=
    fun x y hxy => measureReal_mono (Ici_subset_Ici.mpr hxy)
  refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have heq : ∫⁻ x in Ioi 0, ‖(virtualLaw r).real (Ici x)‖ₑ =
      ∫⁻ t in Ioi 0, (virtualLaw r) {y | t ≤ max y 0} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]
    congr 1
    ext y
    simp only [mem_Ici, mem_ofPred_eq, le_max_iff]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · linarith
  rw [heq, ← key]
  exact hint'.lintegral_lt_top

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
