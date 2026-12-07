/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# The unique real root of the Lotka characteristic equation

For a measurable, nonnegative net maternity density that vanishes at negative ages and
beyond some last reproductive age, is not almost everywhere zero, and is integrable against
every real exponential tilt, the Lotka characteristic equation has exactly one real root.
That root is positive, zero, or negative according as the integral of the density is greater
than, equal to, or less than one. The argument takes age zero to be a Lebesgue-null singleton,
uses dominated convergence for continuity and decay, and bounds growth toward negative infinity
by the positive first age moment.

## References

* F. R. Sharpe and A. J. Lotka, *L. A problem in age-distribution*, Philosophical Magazine,
  series 6, 21(124) (1911), pp. 435–438. https://doi.org/10.1080/14786440408637050
* R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press, 1930,
  ch. II, pp. 26–27 (the sign of the intrinsic rate).
  https://archive.org/details/geneticaltheoryo00fishuoft
* James Holland Jones, *Population Growth in Continuous Time*, Stanford Spring Workshop
  in Formal Demography, May 5, 2008, eqs. (4) and (8), slides 12–14 (unique real root).
  https://web.stanford.edu/~jhj1/teachingdocs/Jones-Renewal050508.pdf
-/

@[expose] public section

namespace Domains.Biology.Ecology.LotkaCharacteristicRoot

open MeasureTheory Filter Topology Real

/-- The **Lotka characteristic function** `f(s) = ∫ e^{-sa} φ(a) da` of a net maternity
function `φ`. -/
noncomputable def charFun (φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ a, exp (-(s * a)) * φ a

/-- Standing hypotheses on a **net maternity function**: measurable, nonnegative, zero at
negative ages and beyond some last age of reproduction `β` (a bounded reproductive span, as in
Jones's notes), not almost everywhere zero, and with `a ↦ e^{-sa} φ(a)` integrable for every
real `s` (true, for example, when `φ` is bounded). -/
structure IsNetMaternity (φ : ℝ → ℝ) : Prop where
  measurable : Measurable φ
  nonneg : ∀ a, 0 ≤ φ a
  eq_zero_of_neg : ∀ a < 0, φ a = 0
  exists_eq_zero_of_gt : ∃ β : ℝ, ∀ a, β < a → φ a = 0
  not_ae_eq_zero : ¬ φ =ᵐ[volume] 0
  integrable_exp : ∀ s : ℝ, Integrable (fun a => exp (-(s * a)) * φ a)

/-- **The Lotka characteristic function at zero.** At rate zero the exponential weight is
one, so the value is the (unweighted) integral of the density. -/
theorem charFun_zero (φ : ℝ → ℝ) : charFun φ 0 = ∫ a, φ a := by
  simp [charFun]

/-- **Restriction to an age set.** For a measurable set `S`, zeroing the maternity function
outside `S` gives the characteristic integral over `S`. -/
theorem charFun_indicator (φ : ℝ → ℝ) (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    charFun (S.indicator φ) s = ∫ a in S, exp (-(s * a)) * φ a := by
  rw [charFun, ← integral_indicator hS]
  congr 1
  funext a
  by_cases ha : a ∈ S <;> simp [ha]

variable {φ : ℝ → ℝ}

private theorem ae_pos_of_maternity_ne_zero (hφ : IsNetMaternity φ) :
    ∀ᵐ a ∂volume, φ a ≠ 0 → 0 < a := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with a ha hne
  exact lt_of_le_of_ne (le_of_not_gt fun h => hne (hφ.eq_zero_of_neg a h)) ha.symm

private theorem tilt_antitone (hφ : IsNetMaternity φ) {s t : ℝ} (hst : s ≤ t) (a : ℝ) :
    exp (-(t * a)) * φ a ≤ exp (-(s * a)) * φ a := by
  by_cases ha : a < 0
  · simp [hφ.eq_zero_of_neg a ha]
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (le_of_not_gt ha))))
      (hφ.nonneg a)

/-- For a net maternity function `φ`, the characteristic function `charFun φ` is strictly
decreasing. -/
theorem charFun_strictAnti (hφ : IsNetMaternity φ) : StrictAnti (charFun φ) := by
  intro s t hst
  have hle := ae_of_all volume (tilt_antitone hφ hst.le)
  apply lt_of_le_of_ne (integral_mono_ae (hφ.integrable_exp t) (hφ.integrable_exp s) hle)
  intro heq
  have hae := (integral_eq_iff_of_ae_le (hφ.integrable_exp t) (hφ.integrable_exp s) hle).mp heq
  apply hφ.not_ae_eq_zero
  filter_upwards [hae, ae_pos_of_maternity_ne_zero hφ] with a ha hpos
  by_contra hne
  have hlt := mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hst (hpos hne))))
    (lt_of_le_of_ne (hφ.nonneg a) (Ne.symm hne))
  exact hlt.ne ha

/-- For a net maternity function `φ`, the characteristic function `charFun φ` is continuous. -/
theorem continuous_charFun (hφ : IsNetMaternity φ) : Continuous (charFun φ) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  refine continuousAt_of_dominated (bound := fun a => exp (-((s - 1) * a)) * φ a)
    (Eventually.of_forall fun t => (hφ.integrable_exp t).aestronglyMeasurable) ?_
    (hφ.integrable_exp (s - 1)) (ae_of_all _ fun a => ?_)
  · filter_upwards [lt_mem_nhds (sub_lt_self s zero_lt_one)] with t ht
    exact ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hφ.nonneg a))]
      exact tilt_antitone hφ ht.le a
  · exact (((continuous_id.mul continuous_const).neg.rexp).mul continuous_const).continuousAt

/-- For a net maternity function `φ`, `charFun φ s → 0` as `s → ∞`. -/
theorem tendsto_charFun_atTop (hφ : IsNetMaternity φ) :
    Tendsto (charFun φ) atTop (𝓝 0) := by
  have h₀ : Integrable φ := by simpa using hφ.integrable_exp 0
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (f := fun _ : ℝ => (0 : ℝ)) (F := fun s a => exp (-(s * a)) * φ a) φ
    (Eventually.of_forall fun s => (hφ.integrable_exp s).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hφ.nonneg a))]
        simpa using tilt_antitone hφ hs a)
    h₀
    (by
      filter_upwards [ae_pos_of_maternity_ne_zero hφ] with a ha
      by_cases hne : φ a = 0
      · simp [hne]
      have hmul : Tendsto (fun s : ℝ => s * a) atTop atTop :=
        tendsto_id.atTop_mul_const (ha hne)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).mul_const (φ a))
  change Tendsto (fun s : ℝ => ∫ a, exp (-(s * a)) * φ a) atTop (𝓝 0)
  simpa only [integral_zero] using h

/-- For a net maternity function `φ`, `charFun φ s → ∞` as `s → -∞`. -/
theorem tendsto_charFun_atBot (hφ : IsNetMaternity φ) :
    Tendsto (charFun φ) atBot atTop := by
  have hnonneg (a : ℝ) : 0 ≤ a * φ a := by
    by_cases ha : a < 0
    · simp [hφ.eq_zero_of_neg a ha]
    · exact mul_nonneg (le_of_not_gt ha) (hφ.nonneg a)
  have hm : Integrable (fun a => a * φ a) := by
    refine (hφ.integrable_exp (-1)).mono' (measurable_id.mul hφ.measurable).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (hnonneg a), neg_one_mul, neg_neg]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp a)) (hφ.nonneg a)
  have hpos : 0 < ∫ a, a * φ a := by
    refine lt_of_le_of_ne (integral_nonneg hnonneg) fun heq => hφ.not_ae_eq_zero ?_
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hm).mp heq.symm
    filter_upwards [hae, ae_pos_of_maternity_ne_zero hφ] with a ha hpos
    by_contra hne
    exact (mul_ne_zero (hpos hne).ne' hne) ha
  refine tendsto_atTop_mono (fun s => ?_) (tendsto_neg_atBot_atTop.atTop_mul_const hpos)
  rw [charFun, ← integral_const_mul]
  refine integral_mono (hm.const_mul (-s)) (hφ.integrable_exp s) fun a => ?_
  change -s * (a * φ a) ≤ exp (-(s * a)) * φ a
  rw [← mul_assoc, neg_mul]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (hφ.nonneg a)

/-- **Unique real root** (Sharpe–Lotka 1911; Fisher 1930, ch. II). Assuming `IsNetMaternity φ`
(so `φ` vanishes outside a bounded reproductive span), the characteristic equation
`∫ e^{-ra} φ(a) da = 1` has exactly one real solution `r`.

Source: Sharpe and Lotka (1911); Fisher (1930), ch. II; Jones, "Population growth in
continuous time" (2008), slides 12–14. -/
theorem existsUnique_charFun_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    ∃! r : ℝ, charFun φ r = 1 := by
  have hlo := ((tendsto_charFun_atTop hφ).eventually (gt_mem_nhds zero_lt_one)).exists
  have hhi := ((tendsto_charFun_atBot hφ).eventually_ge_atTop 1).exists
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (continuous_charFun hφ)
    (hlo.imp fun _ hs => hs.le) hhi
  exact ⟨r, hr, fun s hs => (charFun_strictAnti hφ).injective (hs.trans hr.symm)⟩

/-- **Sign of the intrinsic rate** (Fisher 1930, ch. II). Assuming `IsNetMaternity φ` (so `φ`
vanishes outside a bounded reproductive span), if `r` is the real root of `charFun φ r = 1`,
then `r > 0 ↔ R₀ > 1`, `r = 0 ↔ R₀ = 1` and `r < 0 ↔ R₀ < 1`, where `R₀ = ∫ φ = charFun φ 0`
is the net reproduction number.

Source: Fisher (1930), ch. II, pp. 26–27. -/
theorem sign_of_charFun_eq_one {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) {r : ℝ}
    (hr : charFun φ r = 1) :
    (0 < r ↔ 1 < ∫ a, φ a) ∧ (r = 0 ↔ ∫ a, φ a = 1) ∧ (r < 0 ↔ ∫ a, φ a < 1) := by
  have hanti := charFun_strictAnti hφ
  rw [← charFun_zero φ, ← hr]
  exact ⟨hanti.lt_iff_gt.symm,
    ⟨fun h => congrArg (charFun φ) h.symm, fun h => (hanti.injective h).symm⟩,
    hanti.lt_iff_gt.symm⟩

end Domains.Biology.Ecology.LotkaCharacteristicRoot
