/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.WicksellKibble
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Normalization of the Wicksell–Kibble ratio density

Write `l = θb + (1-b)`, `c = θb - (1-b)`, and `d = l² - 4ρθb(1-b)`. The substitution
`t = (1 + c / √d) / 2` maps `[0,1]` increasingly onto itself. It turns the ratio density
into the symmetric beta density times `dt/db`, so normalization does not require evaluating
a Bessel integral. This also covers the independent boundary `ρ = 0`.
-/

open Set MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.WicksellKibble

noncomputable section

private abbrev lin (θ b : ℝ) := θ * b + (1 - b)
private abbrev dif (θ b : ℝ) := θ * b - (1 - b)
private abbrev disc (θ ρ b : ℝ) := (lin θ b) ^ 2 - 4 * ρ * θ * (b * (1 - b))
private def coord (θ ρ b : ℝ) := (1 + dif θ b / Real.sqrt (disc θ ρ b)) / 2
private def jac (θ ρ b : ℝ) := θ * (1 - ρ) * lin θ b / (disc θ ρ b * Real.sqrt (disc θ ρ b))

private lemma hasDerivAt_coord {θ ρ b : ℝ} (hd : 0 < disc θ ρ b) :
    HasDerivAt (coord θ ρ) (jac θ ρ b) b := by
  have id' := hasDerivAt_id b
  have plus := (id'.const_mul θ).add ((hasDerivAt_const b (1 : ℝ)).sub id')
  have minus := (id'.const_mul θ).sub ((hasDerivAt_const b (1 : ℝ)).sub id')
  have prod := id'.mul ((hasDerivAt_const b (1 : ℝ)).sub id')
  have d' := (plus.pow 2).sub (prod.const_mul (4 * ρ * θ))
  have hs := Real.sqrt_pos.2 hd
  have sq := Real.sq_sqrt hd.le
  apply (((hasDerivAt_const b (1 : ℝ)).add
    (minus.div (d'.sqrt hd.ne') hs.ne')).div_const 2).congr_deriv
  have pol : 2 * (θ + 1) * disc θ ρ b - dif θ b *
      (2 * lin θ b * (θ - 1) - 4 * ρ * θ * (1 - 2 * b)) =
      4 * (θ * (1 - ρ) * lin θ b) := by unfold disc dif lin; ring
  let s := Real.sqrt (disc θ ρ b)
  change (0 + (((θ * 1 - (0 - 1)) * s - dif θ b *
    ((2 * lin θ b ^ 1 * (θ * 1 + (0 - 1)) - 4 * ρ * θ * (1 * (1 - b) + b * (0 - 1))) /
    (2 * s))) / s ^ 2)) / 2 = θ * (1 - ρ) * lin θ b / (disc θ ρ b * s)
  change s ^ 2 = disc θ ρ b at sq
  change 0 < s at hs
  rw [← sq] at pol ⊢
  field_simp [hs.ne']
  linear_combination (norm := ring) pol

private lemma jac_pos {θ ρ b : ℝ} (hθ : 0 < θ) (hρ : ρ < 1) (hb : b ∈ Ioo 0 1) :
    0 < jac θ ρ b := by
  have hd := ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb)
  exact div_pos (mul_pos (mul_pos hθ (sub_pos.mpr hρ))
    (add_pos (mul_pos hθ hb.1) (sub_pos.mpr hb.2))) (mul_pos hd (Real.sqrt_pos.2 hd))

private lemma coord_image {θ ρ : ℝ} (hθ : 0 < θ) (hρ : ρ < 1) :
    coord θ ρ '' Ioo 0 1 = Ioo 0 1 ∧ StrictMonoOn (coord θ ρ) (Icc 0 1) := by
  have hc : ContinuousOn (coord θ ρ) (Icc 0 1) := fun b hb ↦
    (hasDerivAt_coord (ratioDiscriminant_pos hθ hρ hb)).continuousAt.continuousWithinAt
  have hm := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hc (f' := jac θ ρ)
    (fun b hb ↦
      (hasDerivAt_coord (ratioDiscriminant_pos hθ hρ (interior_subset hb))).hasDerivWithinAt)
    (fun b hb ↦ jac_pos hθ hρ (by simpa only [interior_Icc] using hb))
  refine ⟨?_, hm⟩
  rw [hc.image_Ioo_of_strictMonoOn zero_le_one hm]
  simp [coord, disc, lin, dif, Real.sqrt_sq hθ.le, hθ.ne']

private lemma coord_mul_compl {θ ρ b : ℝ} (hd : 0 < disc θ ρ b) :
    coord θ ρ b * (1 - coord θ ρ b) = θ * (1 - ρ) * (b * (1 - b)) / disc θ ρ b := by
  unfold coord
  let s := Real.sqrt (disc θ ρ b)
  have hs : s ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have sq : s ^ 2 = disc θ ρ b := Real.sq_sqrt hd.le
  change (1 + dif θ b / s) / 2 * (1 - (1 + dif θ b / s) / 2) = _
  have pol : disc θ ρ b - (dif θ b) ^ 2 = 4 * θ * (1 - ρ) * (b * (1 - b)) := by
    unfold disc lin dif; ring
  rw [← sq] at pol ⊢
  field_simp [hs]
  linear_combination (norm := ring) pol

private lemma density_change {α θ ρ b : ℝ} (hθ : 0 < θ) (hρ : ρ < 1) (hb : b ∈ Ioo 0 1)
    (ht : coord θ ρ b ∈ Ioo 0 1) :
    ratioPDFReal α θ ρ b = jac θ ρ b * betaPDFReal α α (coord θ ρ b) := by
  let c := θ * (1 - ρ)
  let w := b * (1 - b)
  let d := disc θ ρ b
  have hc : 0 < c := mul_pos hθ (sub_pos.mpr hρ)
  have hw : 0 < w := mul_pos hb.1 (sub_pos.mpr hb.2)
  have hd : 0 < d := ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb)
  have hs : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd _
  have ht' : 0 < coord θ ρ b ∧ coord θ ρ b < 1 := ht
  rw [betaPDFReal, ite_eq_left ht', mul_assoc,
    ← Real.mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le), coord_mul_compl hd]
  rw [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
  change 1 / beta α α * c ^ α * w ^ (α - 1) * lin θ b / d ^ (α + 1 / 2) =
    (c * lin θ b / (d * Real.sqrt d)) * (1 / beta α α * (c * w / d) ^ (α - 1))
  rw [Real.div_rpow (mul_pos hc hw).le hd.le, Real.mul_rpow hc.le hw.le,
    Real.rpow_sub_one hc.ne', Real.rpow_sub_one hd.ne', Real.sqrt_eq_rpow,
    Real.rpow_add hd]
  field_simp [hc.ne', hd.ne', hs.ne', (Real.rpow_pos_of_pos hd α).ne']

private lemma lintegral_on_unit {g : ℝ → ℝ≥0∞} (hg : ∀ x ∉ Ioo (0 : ℝ) 1, g x = 0) :
    ∫⁻ x, g x = ∫⁻ x in Ioo 0 1, g x := by
  rw [← lintegral_indicator measurableSet_Ioo]
  exact congrArg (fun f : ℝ → ℝ≥0∞ ↦ ∫⁻ x, f x)
    (funext fun x ↦ ((Ioo (0 : ℝ) 1).indicator_apply_eq_self.mpr (fun h ↦ hg x h)).symm)

/-- The closed-form density integrates to one for positive shape and rate ratio, including
the independent boundary. Proof: transport the normalized symmetric beta density along
`b ↦ (1 + (θb - (1-b)) / √d) / 2` on the open unit interval. -/
public theorem lintegral_ratioPDFReal {α θ ρ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hρ : ρ < 1) :
    ∫⁻ b, ENNReal.ofReal (ratioPDFReal α θ ρ b) = 1 := by
  obtain ⟨hi, hm⟩ := coord_image hθ hρ
  have hc := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
    (fun b hb ↦
      (hasDerivAt_coord (ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb))).hasDerivWithinAt)
    (hm.monotoneOn.mono Ioo_subset_Icc_self) (betaPDF α α)
  rw [hi] at hc
  rw [lintegral_on_unit (fun b hb ↦ by
    simp [ratioPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb)])]
  calc
    _ = ∫⁻ b in Ioo 0 1, ENNReal.ofReal (jac θ ρ b) * betaPDF α α (coord θ ρ b) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro b hb
      have ht : coord θ ρ b ∈ Ioo 0 1 := hi ▸ mem_image_of_mem _ hb
      change ENNReal.ofReal (ratioPDFReal α θ ρ b) =
        ENNReal.ofReal (jac θ ρ b) * ENNReal.ofReal (betaPDFReal α α (coord θ ρ b))
      rw [density_change hθ hρ hb ht, ENNReal.ofReal_mul (jac_pos hθ hρ hb).le]
    _ = ∫⁻ t in Ioo 0 1, betaPDF α α t := hc.symm
    _ = ∫⁻ t, betaPDF α α t := (lintegral_on_unit (fun t ht ↦ by
      simp [betaPDF, betaPDFReal, ite_eq_right (show ¬ (0 < t ∧ t < 1) from ht)])).symm
    _ = 1 := lintegral_betaPDF_eq_one hα hα

end

end ProbabilityTheory.WicksellKibble
