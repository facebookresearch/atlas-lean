/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Domains.Biology.Ecology.LotkaCharacteristicRoot
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Shape of the Lotka characteristic function

For a net maternity function `φ`, the characteristic function `charFun φ` is continuous and
strictly decreasing on `ℝ`, tends to `∞` at `-∞` and to `0` at `∞`. This module proves
`charFun_shape`.

## References

* J. H. Jones, "Population growth in continuous time", Stanford Spring Workshop in Formal
  Demography, 5 May 2008, "Analyzing the characteristic equation", slides 12–14,
  eqs. (8)–(9).
-/

@[expose] public section

namespace Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape

open MeasureTheory Filter Topology Real
open Domains.Biology.Ecology.LotkaCharacteristicRoot (IsNetMaternity charFun)

private theorem ae_pos_of_maternity_ne_zero {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    ∀ᵐ a ∂volume, φ a ≠ 0 → 0 < a := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with a ha hne
  exact lt_of_le_of_ne (le_of_not_gt fun h => hne (hφ.eq_zero_of_neg a h)) ha.symm

private theorem tilt_antitone {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) {s t : ℝ}
    (hst : s ≤ t) (a : ℝ) :
    exp (-(t * a)) * φ a ≤ exp (-(s * a)) * φ a := by
  by_cases ha : a < 0
  · simp [hφ.eq_zero_of_neg a ha]
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (le_of_not_gt ha))))
      (hφ.nonneg a)

private theorem charFun_strictAnti {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    StrictAnti (charFun φ) := by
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

private theorem continuous_charFun {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    Continuous (charFun φ) := by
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

private theorem tendsto_charFun_atTop {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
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

private theorem tendsto_charFun_atBot {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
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

/-- **Shape of the characteristic function** (Jones 2008). Assuming `IsNetMaternity φ`
(measurable, nonnegative, vanishing on negative ages and beyond some age `β`, not almost
everywhere zero, with `a ↦ e^{-sa} φ(a)` integrable for every `s : ℝ`), `charFun φ` is
continuous and strictly decreasing on `ℝ`, with `charFun φ s → ∞` as `s → -∞` and
`charFun φ s → 0` as `s → ∞`.

Source: Jones, "Population growth in continuous time" (2008), slides 12–14, eqs. (8)–(9). -/
theorem charFun_shape {φ : ℝ → ℝ} (hφ : IsNetMaternity φ) :
    Continuous (charFun φ) ∧ StrictAnti (charFun φ) ∧
      Tendsto (charFun φ) atBot atTop ∧ Tendsto (charFun φ) atTop (𝓝 0) := by
  exact ⟨continuous_charFun hφ, charFun_strictAnti hφ, tendsto_charFun_atBot hφ,
    tendsto_charFun_atTop hφ⟩

end Domains.Biology.Ecology.LotkaCharacteristicEquationCharFunShape
