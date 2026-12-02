/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import MathlibExt.InformationTheory.FDivergence
public import MathlibExt.Probability.TotalVariationDistance
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import MathlibExt.InformationTheory.MeasurePinsker

/-!
# Hockey-stick divergence

For probability mass functions `p` and `q` and a finite nonnegative factor `c`, the
hockey-stick divergence is the sum of the positive parts of `p x - c * q x`. No support
inclusion is assumed: an atom where `q x = 0` contributes all of `p x`. PMFs have countable
support, so the ambient type need not itself be countable.

The divergence takes values in `[0, 1]`, is antitone in `c`, and vanishes exactly when
`p x ≤ c * q x` at every atom. At `c = 1` it is the total variation distance between the
induced measures on any measurable space with measurable singletons. On a finite type with
strictly positive `q`, it agrees with `FDivergence.fDiv` for `t ↦ max (t - c) 0`.

## References

* Borja Balle, Gilles Barthe and Marco Gaboardi, *Privacy Amplification by Subsampling: Tight
  Analyses via Couplings and Divergences*, NeurIPS 31 (2018), Section 2, equation (2), discrete
  formula for `c ≥ 1`. Here the same positive-part formula is used also for `0 ≤ c < 1`.
* Cynthia Dwork and Aaron Roth, *The Algorithmic Foundations of Differential Privacy*,
  Foundations and Trends in Theoretical Computer Science 9 (2014), Definition 2.4, for the
  event inequality at `c = exp ε`. The truncated excess sum used here is the same quantity
  (before conversion to `ℝ`) as in `CSLibExt/Privacy/ApproximateDifferentialPrivacy.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.InformationTheory.HockeyStickDivergence

variable {X : Type*}

/-- **Hockey-stick divergence.** For PMFs `p` and `q` and any finite factor `c ≥ 0`, sum the
positive parts `max (p(x) - c * q(x)) 0` in real numbers over all atoms. The definition uses
truncated subtraction in `ℝ≥0∞` before converting the finite sum to `ℝ`. In particular, atoms
with `q(x) = 0` contribute `p(x)`, and at `c = 0` the sum is the full mass of `p`. The PMFs have
countable support even if the ambient type is not countable.

Source: Borja Balle, Gilles Barthe and Marco Gaboardi, *Privacy Amplification by Subsampling:
Tight Analyses via Couplings and Divergences*, NeurIPS 31 (2018), Section 2, equation (2),
discrete formula. The same formula here applies to `0 ≤ c < 1` as well as the source's `c ≥ 1`. -/
noncomputable def hockeyStick (p q : PMF X) (c : ℝ≥0) : ℝ :=
  (∑' x, (p x - (c : ℝ≥0∞) * q x)).toReal

private theorem tsum_tsub_le_one (p q : PMF X) (c : ℝ≥0) :
    (∑' x, (p x - (c : ℝ≥0∞) * q x)) ≤ 1 :=
  p.tsum_coe ▸ tsum_le_tsum fun _ ↦ tsub_le_self

private theorem tsum_tsub_ne_top (p q : PMF X) (c : ℝ≥0) :
    (∑' x, (p x - (c : ℝ≥0∞) * q x)) ≠ ∞ :=
  ((tsum_tsub_le_one p q c).trans_lt ENNReal.one_lt_top).ne

/-- **Real sum formula.** For PMFs and a finite nonnegative factor `c`, the divergence is the
sum over the alphabet of `max (p(x) - c * q(x)) 0` with the atom masses taken as real numbers. -/
theorem hockeyStick_eq_tsum (p q : PMF X) (c : ℝ≥0) :
    hockeyStick p q c = ∑' x, max ((p x).toReal - (c : ℝ) * (q x).toReal) 0 := by
  rw [hockeyStick, ENNReal.tsum_toReal_eq fun x ↦
    ne_top_of_le_ne_top (p.apply_ne_top x) tsub_le_self]
  apply tsum_congr
  intro x
  have hfin : (c : ℝ≥0∞) * q x ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)
  calc
    (p x - (c : ℝ≥0∞) * q x).toReal =
        (ENNReal.ofReal ((p x).toReal - ((c : ℝ≥0∞) * q x).toReal)).toReal := by
      rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (p.apply_ne_top x), ENNReal.ofReal_toReal hfin]
    _ = _ := by rw [ENNReal.toReal_ofReal', ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- **Range of the hockey-stick divergence.** Between two PMFs, the divergence lies in
`[0, 1]` at every finite nonnegative factor. -/
theorem hockeyStick_mem_Icc (p q : PMF X) (c : ℝ≥0) : hockeyStick p q c ∈ Set.Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa only [hockeyStick, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (tsum_tsub_le_one p q c)

/-- **Antitonicity in the factor.** For fixed PMFs, increasing the finite nonnegative factor
can only decrease the hockey-stick divergence. -/
theorem hockeyStick_antitone (p q : PMF X) : Antitone (hockeyStick p q) := by
  intro a b hab
  unfold hockeyStick
  exact ENNReal.toReal_mono (tsum_tsub_ne_top p q a) <|
    tsum_le_tsum fun x ↦
      tsub_le_tsub_left (mul_le_mul' (ENNReal.coe_le_coe.mpr hab) le_rfl) _

/-- **Vanishing criterion.** The hockey-stick divergence of `p` from `q` at a finite
nonnegative factor `c` is zero exactly when the atom masses satisfy `p(x) ≤ c * q(x)` everywhere. -/
theorem hockeyStick_eq_zero_iff (p q : PMF X) (c : ℝ≥0) :
    hockeyStick p q c = 0 ↔ ∀ x, p x ≤ (c : ℝ≥0∞) * q x := by
  rw [hockeyStick, ENNReal.toReal_eq_zero_iff, or_iff_left (tsum_tsub_ne_top p q c),
    tsum_eq_zero_iff]
  simp only [tsub_eq_zero_iff_le]

/-- **Finite f-divergence formula.** On a finite type, if `q` has positive mass at every atom,
the hockey-stick divergence at any finite nonnegative factor `c` agrees with the finite
`fDiv` for the function `t ↦ max (t - c) 0`, using real-valued masses. -/
theorem hockeyStick_eq_fDiv [Fintype X] (p q : PMF X) (c : ℝ≥0) (hq : ∀ x, 0 < q x) :
    hockeyStick p q c = FDivergence.fDiv (fun t ↦ max (t - (c : ℝ)) 0)
      (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [hockeyStick_eq_tsum, tsum_fintype, FDivergence.fDiv]
  apply Finset.sum_congr rfl
  intro x _
  have hqx : 0 < (q x).toReal := ENNReal.toReal_pos (hq x).ne' (q.apply_ne_top x)
  rw [mul_max_of_nonneg _ _ hqx.le, mul_zero, mul_sub,
    mul_comm (q x).toReal ((p x).toReal / (q x).toReal), div_mul_cancel₀ _ hqx.ne',
    mul_comm (q x).toReal (c : ℝ)]

private theorem pmf_measure_real_eq_tsum [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (s : Set X) : p.toMeasure.real s = ∑' x, (s.indicator p x).toReal := by
  rw [measureReal_def, p.toMeasure_apply_eq_tsum, ENNReal.tsum_toReal_eq]
  exact fun x ↦ ne_top_of_le_ne_top (p.apply_ne_top x) (Set.indicator_le_self s p x)

/-- **Total variation at factor one.** For PMFs on a measurable space with measurable
singletons, the hockey-stick divergence at factor `1` is the total variation distance of
their induced probability measures, with the convention `sup_S |p(S) - q(S)|` over measurable
sets `S`. -/
theorem hockeyStick_one [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) :
    hockeyStick p q 1 = Probability.TotalVariationDistance.totalVariationDist
      p.toMeasure q.toMeasure := by
  classical
  let s : Set X := {x | q x < p x}
  have hs : MeasurableSet s := (p.support_countable.mono fun x hx ↦
    (p.apply_pos_iff x).mp ((zero_le : (0 : ℝ≥0∞) ≤ q x).trans_lt hx)).measurableSet
  have hHahn : IsHahnDecomposition q.toMeasure p.toMeasure s := by
    refine ⟨hs, Measure.le_iff'.mpr fun t ↦ ?_, Measure.le_iff'.mpr fun t ↦ ?_⟩
    · rw [Measure.restrict_apply' hs, Measure.restrict_apply' hs, q.toMeasure_apply_eq_tsum,
        p.toMeasure_apply_eq_tsum]
      refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : x ∈ t ∩ s
      · simpa only [Set.indicator_of_mem hx] using (show q x < p x from hx.2).le
      · simp only [Set.indicator_of_notMem hx, le_rfl]
    · rw [Measure.restrict_apply' hs.compl, Measure.restrict_apply' hs.compl,
        q.toMeasure_apply_eq_tsum, p.toMeasure_apply_eq_tsum]
      refine tsum_le_tsum fun x ↦ ?_
      by_cases hx : x ∈ t ∩ sᶜ
      · simpa only [Set.indicator_of_mem hx] using le_of_not_gt (show ¬ q x < p x from hx.2)
      · simp only [Set.indicator_of_notMem hx, le_rfl]
  rw [Probability.TotalVariationDistance.totalVariationDist_comm,
    MeasurePinsker.totalVariationDist_eq_of_isHahnDecomposition hHahn, hockeyStick_eq_tsum,
    pmf_measure_real_eq_tsum, pmf_measure_real_eq_tsum,
    ← (ENNReal.summable_toReal (p.tsum_coe_indicator_ne_top s)).tsum_sub
      (ENNReal.summable_toReal (q.tsum_coe_indicator_ne_top s))]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ s
  · have hlt : q x < p x := hx
    have h := ENNReal.toReal_mono (p.apply_ne_top x) hlt.le
    simp [Set.indicator_of_mem hx, max_eq_left (sub_nonneg.mpr h)]
  · have h := ENNReal.toReal_mono (q.apply_ne_top x) (le_of_not_gt (show ¬ q x < p x from hx))
    simp [Set.indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr h)]

end MathlibExt.InformationTheory.HockeyStickDivergence
