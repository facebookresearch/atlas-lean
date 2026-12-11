/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Preprocessing
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiFunctions
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import MathlibExt.GameTheory.MechanismDesign.JQPotential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The slack of a dilated triangular buyer, with and without its atom

Precision `ε = 1/2`, so `u* = R⁻¹(1/2)` lies in `(2, 3)`.

**The law.** The input buyer is the triangular law `TRI(3, 1/10)` (`triLaw` with top value `3` and
scale `1/3`). Dilating its virtual values by `1 + ε = 3/2` gives `TRI(2, 1/10)` (top value `2`,
scale `2/9`). Their potentials are `pricingPotential` of the left-continuous CDF
`F(p) = P[v < p]`, the paper's convention under which a buyer whose value equals the price buys:

* `ψₗ(p) = ln(11/9)` for `0 < p ≤ 2` and `0` for `p > 2` (the atom at `2` still counts at `p = 2`);
* inequality (31) holds through the input law: `ψₗ(p) ≤ ψ₃((3/2) p) ≤ R((3/2) p)`;
* `δ* = ½ ln(16/11)`, attained at the atom `p = 2`;
* the step size uses this buyer's top price `v = 2` and `κ = 1 - P[v ≥ 2] = 9/10`. These are the
  parameter values of this one instance; the bounds on `v*` and `κ*` in Lemma 13 are not proved.

**An abstract cut.** The function `ψ(p) = ln(11/9)` for `p < 2` and `0` for `p ≥ 2` agrees with
`ψₗ` except at `2`. It is not the potential of a triangular law at its atom; it is an arbitrary
real function satisfying the premises. Its slack has the same value `½ ln(16/11)`, now a left
limit at `2` that no `p ∈ (1, u*]` attains.

Both satisfy `ε²/16 ≤ δ* ≤ ε/2` (but not `δ* ≥ ε/2`), and both hybrid instances satisfy (C2) at
every price `p > 1`. Falsifiers: without `Ψ(u*) ≥ 0` the bound `δ* ≤ ε/2` fails (`Ψ ≡ -1`),
without (31) the bound `δ* ≥ ε²/16` fails (`Ψ = R`), and without the cut (C2) fails above `u*`.
-/

open Real Set Filter Topology MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

namespace PreprocessingTest

/-- An abstract potential cut just below `2`. It agrees with the potential of `TRI(2, 1/10)`
except at the atom `2`, where it is `0`. -/
noncomputable def ψ (p : ℝ) : ℝ := if p < 2 then Real.log (11 / 9) else 0

lemma R_two : R 2 = Real.log (16 / 9) := by
  rw [R, show (2 : ℝ) ^ 2 / (2 ^ 2 - 1) = 4 / 3 by norm_num, show (16 / 9 : ℝ) = (4 / 3) ^ 2 by
    norm_num, Real.log_pow]
  norm_num

lemma R_three : R 3 = 3 * Real.log (9 / 8) := by
  rw [R, show (3 : ℝ) ^ 2 / (3 ^ 2 - 1) = 9 / 8 by norm_num]

lemma log_four_thirds_gt : 1 / 4 < Real.log (4 / 3) := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  norm_num at h ⊢
  linarith

lemma half_lt_R_two : 1 / 2 < R 2 := by
  rw [R_two, show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.log_pow]
  have := log_four_thirds_gt
  push_cast
  linarith

/-- `u* = R⁻¹(1/2)` lies in `(2, 3)`. -/
lemma uStar_mem : 2 < Rinv (1 / 2) ∧ Rinv (1 / 2) < 3 := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hu := one_lt_Rinv h0
  have hR := R_Rinv h0
  constructor
  · by_contra h
    push Not at h
    have := strictAntiOn_R.antitoneOn hu (show (1 : ℝ) < 2 by norm_num) h
    rw [hR] at this
    linarith [half_lt_R_two]
  · by_contra h
    push Not at h
    have hle := MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.alaeiV_le hu
    rw [hR, le_div_iff₀ (by nlinarith)] at hle
    nlinarith

lemma log_eleven_ninths_le_R_three : Real.log (11 / 9) ≤ R 3 := by
  rw [R_three, show (3 : ℝ) * Real.log (9 / 8) = Real.log ((9 / 8) ^ 3) by
    rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- Inequality (31) for the dilated buyer. -/
lemma ψ_le (p : ℝ) (hp : p ∈ Ioc 1 (Rinv (1 / 2))) : ψ p ≤ R ((1 + 1 / 2) * p) := by
  have hp1 : 1 < (1 + 1 / 2) * p := by nlinarith [hp.1]
  unfold ψ
  split_ifs with h
  · have h3 : (1 + 1 / 2) * p ≤ 3 := by linarith
    exact log_eleven_ninths_le_R_three.trans
      (strictAntiOn_R.antitoneOn hp1 (show (1 : ℝ) < 3 by norm_num) h3)
  · exact (R_pos hp1).le

lemma ψ_uStar : ψ (Rinv (1 / 2)) = 0 := by
  unfold ψ
  rw [ite_eq_right (not_lt.2 uStar_mem.1.le)]

lemma ψ_top (p : ℝ) (hp : Rinv (1 / 2) < p) : ψ p = 0 := by
  unfold ψ
  rw [ite_eq_right (not_lt.2 (uStar_mem.1.trans hp).le)]

lemma log_sixteen_elevenths : R 2 - Real.log (11 / 9) = Real.log (16 / 11) := by
  rw [R_two, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

lemma log_sixteen_elevenths_lt_half : Real.log (16 / 11) < 1 / 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 / 11 by norm_num)
  linarith

/-- Every value of `R - ψ` on `(1, u*]` lies strictly above `ln(16/11)`. -/
lemma lt_R_sub_ψ (p : ℝ) (hp : p ∈ Ioc 1 (Rinv (1 / 2))) : Real.log (16 / 11) < R p - ψ p := by
  unfold ψ
  split_ifs with h
  · have := strictAntiOn_R hp.1 (show (1 : ℝ) < 2 by norm_num) h
    linarith [log_sixteen_elevenths]
  · have h2 := strictAntiOn_R.antitoneOn (show (1 : ℝ) < 2 by norm_num) hp.1 (not_lt.1 h)
    have hu := strictAntiOn_R.antitoneOn hp.1 (one_lt_Rinv (by norm_num : (0 : ℝ) < 1 / 2)) hp.2
    rw [R_Rinv (by norm_num)] at hu
    linarith [log_sixteen_elevenths_lt_half]

/-- **The slack is a non-attained infimum.** `δ* = ½ ln(16/11)`. -/
theorem slackParam_ψ : slackParam (1 / 2) ψ = (1 / 2) * Real.log (16 / 11) := by
  unfold slackParam
  congr 1
  refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨_, ⟨Rinv (1 / 2), ⟨one_lt_Rinv (by norm_num), le_rfl⟩, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (lt_R_sub_ψ p hp).le
  · intro b hb
    have hc : ContinuousAt R 2 :=
      continuousOn_R.continuousAt (Ioi_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    have ht : Tendsto (fun p => R p - Real.log (11 / 9)) (𝓝[<] 2)
        (𝓝 (R 2 - Real.log (11 / 9))) :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    rw [← log_sixteen_elevenths]
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with p hp
    have hmem : p ∈ Ioc 1 (Rinv (1 / 2)) := ⟨hp.1, (hp.2.trans uStar_mem.1).le⟩
    have := hb ⟨p, hmem, rfl⟩
    simpa [ψ, hp.2] using this

/-- No price in `(1, u*]` attains the infimum. -/
example : ∀ p ∈ Ioc 1 (Rinv (1 / 2)), R p - ψ p ≠ 2 * slackParam (1 / 2) ψ := by
  intro p hp h
  rw [slackParam_ψ] at h
  have := lt_R_sub_ψ p hp
  linarith

/-- The slack bounds of Lemma 13 for the abstract cut: `ε²/16 ≤ δ* ≤ ε/2`. -/
example : (1 / 2 : ℝ) ^ 2 / 16 ≤ slackParam (1 / 2) ψ ∧ slackParam (1 / 2) ψ ≤ 1 / 2 / 2 :=
  ⟨slackParam_ge (by norm_num) (by norm_num) ψ_le,
    slackParam_le (by norm_num) (by norm_num) ψ_le (by rw [ψ_uStar])⟩

/-- **Falsifier: a mistaken constant.** `δ* ≥ ε/2` fails here. -/
example : ¬ (1 / 2 / 2 : ℝ) ≤ slackParam (1 / 2) ψ := by
  rw [slackParam_ψ]
  linarith [log_sixteen_elevenths_lt_half]

/-- The continuum threshold `γ* = R⁻¹(δ*)` lies above `u*` and below `1 + 16/ε² = 65`. -/
example : Rinv (1 / 2) < Rinv (slackParam (1 / 2) ψ) ∧ Rinv (slackParam (1 / 2) ψ) ≤ 65 := by
  refine ⟨uStar_lt_gammaStar (by norm_num) (by norm_num) ψ_le (by rw [ψ_uStar]), ?_⟩
  have := (gammaStar_le (by norm_num) (by norm_num) ψ_le).1
  norm_num at this ⊢
  exact this

/-- **Constraint (C2) for the hybrid instance** at every price above `1`. -/
example (p : ℝ) (hp : 1 < p) :
    R (max p (Rinv (slackParam (1 / 2) ψ))) + ψ p ≤ R p :=
  hybrid_feasible (by norm_num) (by norm_num) ψ_le (by rw [ψ_uStar]) ψ_top hp

/-- Inequality (1) at `p = 3/2`: slack `δ* = ½ ln(16/11)` below the cut. -/
example :
    R (Rinv (slackParam (1 / 2) ψ)) + ψ (3 / 2) ≤ R (3 / 2) - (1 / 2) * Real.log (16 / 11) := by
  rw [← slackParam_ψ]
  exact hybrid_slack (by norm_num) (by norm_num) ψ_le
    ⟨by norm_num, (show (3 / 2 : ℝ) ≤ 2 by norm_num).trans uStar_mem.1.le⟩

/-! ### Falsifiers for dropped premises -/

/-- **Without `Ψ(u*) ≥ 0`.** For `Ψ ≡ -1`, inequality (31) holds, `δ* = (ε + 1)/2 = 3/4`, and the
bound `δ* ≤ ε/2` fails. -/
example : (∀ p ∈ Ioc 1 (Rinv (1 / 2)), (fun _ : ℝ => (-1 : ℝ)) p ≤ R ((1 + 1 / 2) * p)) ∧
    slackParam (1 / 2) (fun _ => -1) = 3 / 4 ∧ ¬ slackParam (1 / 2) (fun _ => -1) ≤ 1 / 2 / 2 := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hval : slackParam (1 / 2) (fun _ => -1) = 3 / 4 := by
    unfold slackParam
    rw [show sInf ((fun p => R p - (fun _ : ℝ => (-1 : ℝ)) p) '' Ioc 1 (Rinv (1 / 2))) = 3 / 2 from
      IsLeast.csInf_eq ⟨⟨Rinv (1 / 2), ⟨one_lt_Rinv h0, le_rfl⟩, by
        simp only [R_Rinv h0]; norm_num⟩, by
        rintro _ ⟨p, hp, rfl⟩
        have := strictAntiOn_R.antitoneOn hp.1 (one_lt_Rinv h0) hp.2
        rw [R_Rinv h0] at this
        simp only
        linarith⟩]
    norm_num
  refine ⟨fun p hp => ?_, hval, by rw [hval]; norm_num⟩
  have : 1 < (1 + 1 / 2) * p := by nlinarith [hp.1]
  linarith [R_pos this]

/-- **Without inequality (31).** For `Ψ = R`, `δ* = 0 < ε²/16`. -/
example : slackParam (1 / 2) R = 0 ∧ ¬ (1 / 2 : ℝ) ^ 2 / 16 ≤ slackParam (1 / 2) R := by
  have h : slackParam (1 / 2) R = 0 := by
    unfold slackParam
    have : (fun p => R p - R p) '' Ioc 1 (Rinv (1 / 2)) = {0} := by
      ext y
      simp only [sub_self, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨Rinv (1 / 2),
        ⟨one_lt_Rinv (by norm_num), le_rfl⟩, h.symm⟩⟩
    rw [this, csInf_singleton, mul_zero]
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Without the cut.** If the discrete potential equals `R` above `u*`, (C2) fails at `p = 3`. -/
example : ¬ ∀ p, 1 < p → R (max p (Rinv (slackParam (1 / 2) ψ))) +
    (if p ≤ Rinv (1 / 2) then ψ p else R p) ≤ R p := by
  intro h
  have h3 := h 3 (by norm_num)
  rw [ite_eq_right (not_le.2 uStar_mem.2)] at h3
  have : 0 < R (max 3 (Rinv (slackParam (1 / 2) ψ))) :=
    R_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  linarith

/-! ### The triangular law `TRI(2, 1/10)` and its own potential -/

open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing (TriParam triLaw triLaw_Iio_toReal
  acceptProb acceptProb_triLaw)

/-- `TRI(2, 1/10)`: top value `2`, scale `2/9`, atom mass `(2/9)/(2 + 2/9) = 1/10`. -/
noncomputable def θ₂ : TriParam := ⟨2, 2 / 9, by norm_num, by norm_num⟩

/-- `TRI(3, 1/10)`: top value `3`, scale `1/3`, atom mass `(1/3)/(3 + 1/3) = 1/10`. -/
noncomputable def θ₃ : TriParam := ⟨3, 1 / 3, by norm_num, by norm_num⟩

/-- The potential of `triLaw θ` for the left-continuous CDF `p ↦ P[v < p]`. -/
noncomputable def lawPotential (θ : TriParam) (p : ℝ) : ℝ :=
  pricingPotential (fun x => (triLaw θ).real (Iio x)) p

/-- At a positive price, the potential of `triLaw θ` is `ln(1 + θ.r)` up to and including the
top value, and `0` above it. -/
lemma lawPotential_eq (θ : TriParam) {p : ℝ} (hp : 0 < p) :
    lawPotential θ p = if p ≤ θ.v then Real.log (1 + θ.r) else 0 := by
  have hr := θ.r_pos
  unfold lawPotential pricingPotential
  beta_reduce
  rw [measureReal_def, triLaw_Iio_toReal θ hp]
  split_ifs with h
  · congr 1
    field_simp
    ring
  · norm_num

lemma ψₗ_eq {p : ℝ} (hp : 0 < p) :
    lawPotential θ₂ p = if p ≤ 2 then Real.log (11 / 9) else 0 := by
  rw [lawPotential_eq θ₂ hp]
  simp only [θ₂]
  norm_num

lemma ψ₃_eq {p : ℝ} (hp : 0 < p) :
    lawPotential θ₃ p = if p ≤ 3 then Real.log (4 / 3) else 0 := by
  rw [lawPotential_eq θ₃ hp]
  simp only [θ₃]
  norm_num

/-- **Negative control.** At the atom `2` the law's potential is `ln(11/9)`, while the abstract
cut `ψ` is `0`. -/
example : lawPotential θ₂ 2 = Real.log (11 / 9) ∧ ψ 2 = 0 ∧ lawPotential θ₂ 2 ≠ ψ 2 := by
  have h2 : lawPotential θ₂ 2 = Real.log (11 / 9) := by
    rw [ψₗ_eq (by norm_num), ite_eq_left (le_refl _)]
  have hψ : ψ 2 = 0 := by unfold ψ; rw [ite_eq_right (lt_irrefl _)]
  refine ⟨h2, hψ, ?_⟩
  rw [h2, hψ]
  exact (Real.log_pos (by norm_num)).ne'

/-- Constraint (C2) for the input buyer `TRI(3, 1/10)`: `ψ₃(x) ≤ R(x)` for `x > 1`. -/
lemma ψ₃_le_R {x : ℝ} (hx : 1 < x) : lawPotential θ₃ x ≤ R x := by
  rw [ψ₃_eq (by linarith)]
  split_ifs with h
  · refine le_trans ?_ (strictAntiOn_R.antitoneOn hx (show (1 : ℝ) < 3 by norm_num) h)
    rw [R_three, show (3 : ℝ) * Real.log (9 / 8) = Real.log ((9 / 8) ^ 3) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by norm_num) (by norm_num)
  · exact (R_pos hx).le

/-- **Inequality (31) through the input law:** `ψₗ(p) ≤ ψ₃((3/2) p) ≤ R((3/2) p)` on `(1, u*]`. -/
lemma ψₗ_le (p : ℝ) (hp : p ∈ Ioc 1 (Rinv (1 / 2))) :
    lawPotential θ₂ p ≤ R ((1 + 1 / 2) * p) := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 1 < (1 + 1 / 2) * p := by nlinarith [hp.1]
  refine le_trans ?_ (ψ₃_le_R hp1)
  rw [ψₗ_eq hp0, ψ₃_eq (by linarith)]
  split_ifs with h1 h2 h2
  · exact Real.log_le_log (by norm_num) (by norm_num)
  · exact absurd (by linarith : (1 + 1 / 2) * p ≤ 3) h2
  · exact Real.log_nonneg (by norm_num)
  · exact le_rfl

lemma ψₗ_uStar : lawPotential θ₂ (Rinv (1 / 2)) = 0 := by
  rw [ψₗ_eq (by linarith [uStar_mem.1]), ite_eq_right (not_le.2 uStar_mem.1)]

lemma ψₗ_top (p : ℝ) (hp : Rinv (1 / 2) < p) : lawPotential θ₂ p = 0 := by
  rw [ψₗ_eq (by linarith [uStar_mem.1]), ite_eq_right (not_le.2 (uStar_mem.1.trans hp))]

/-- **The law's slack is attained at the atom.** `δ* = ½ ln(16/11)`, and `p = 2` attains the
infimum. -/
theorem slackParam_ψₗ : slackParam (1 / 2) (lawPotential θ₂) = (1 / 2) * Real.log (16 / 11) := by
  have h2mem : (2 : ℝ) ∈ Ioc 1 (Rinv (1 / 2)) := ⟨by norm_num, uStar_mem.1.le⟩
  unfold slackParam
  congr 1
  refine IsLeast.csInf_eq ⟨⟨2, h2mem, ?_⟩, ?_⟩
  · simp only
    rw [ψₗ_eq (by norm_num), ite_eq_left (le_refl _), log_sixteen_elevenths]
  · rintro _ ⟨p, hp, rfl⟩
    simp only
    rw [ψₗ_eq (by linarith [hp.1])]
    split_ifs with h
    · have := strictAntiOn_R.antitoneOn hp.1 (show (1 : ℝ) < 2 by norm_num) h
      linarith [log_sixteen_elevenths]
    · have hu := strictAntiOn_R.antitoneOn hp.1
        (one_lt_Rinv (by norm_num : (0 : ℝ) < 1 / 2)) hp.2
      rw [R_Rinv (by norm_num)] at hu
      linarith [log_sixteen_elevenths_lt_half]

/-- The law's slack and the abstract cut's slack have the same value. -/
example : slackParam (1 / 2) (lawPotential θ₂) = slackParam (1 / 2) ψ := by
  rw [slackParam_ψₗ, slackParam_ψ]

/-- Attained for the law, at `p = 2`; not attained for the abstract cut. -/
example : (∃ p ∈ Ioc 1 (Rinv (1 / 2)), R p - lawPotential θ₂ p =
      2 * slackParam (1 / 2) (lawPotential θ₂)) ∧
    ∀ p ∈ Ioc 1 (Rinv (1 / 2)), R p - ψ p ≠ 2 * slackParam (1 / 2) ψ := by
  refine ⟨⟨2, ⟨by norm_num, uStar_mem.1.le⟩, ?_⟩, fun p hp h => ?_⟩
  · rw [slackParam_ψₗ, ψₗ_eq (by norm_num), ite_eq_left (le_refl _), log_sixteen_elevenths]
    ring
  · rw [slackParam_ψ] at h
    have := lt_R_sub_ψ p hp
    linarith

/-- Lemma 13's slack bounds and (C2) for the hybrid instance built from the law. -/
example : (1 / 2 : ℝ) ^ 2 / 16 ≤ slackParam (1 / 2) (lawPotential θ₂) ∧
    slackParam (1 / 2) (lawPotential θ₂) ≤ 1 / 2 / 2 ∧
    ∀ p, 1 < p → R (max p (Rinv (slackParam (1 / 2) (lawPotential θ₂)))) +
      lawPotential θ₂ p ≤ R p :=
  ⟨slackParam_ge (by norm_num) (by norm_num) ψₗ_le,
    slackParam_le (by norm_num) (by norm_num) ψₗ_le (by rw [ψₗ_uStar]),
    fun _ hp => hybrid_feasible (by norm_num) (by norm_num) ψₗ_le (by rw [ψₗ_uStar]) ψₗ_top hp⟩

/-- This buyer's no-sale probability at its top price is `1 - P[v ≥ 2] = 9/10`. -/
lemma kappa_θ₂ : 1 - acceptProb (triLaw θ₂) θ₂.v = 9 / 10 := by
  rw [acceptProb_triLaw, ite_eq_right (lt_irrefl _)]
  simp only [θ₂]
  norm_num

/-- **The step size for this instance**, with `v = θ₂.v = 2` (the buyer's top price) and
`κ = 1 - P[v ≥ 2] = 9/10`: positive and below `δ*`. -/
example : 0 < (θ₂.v - 1) / (3 * Rinv (slackParam (1 / 2) (lawPotential θ₂)) ^ 2) *
      (1 - acceptProb (triLaw θ₂) θ₂.v) * slackParam (1 / 2) (lawPotential θ₂) ∧
    (θ₂.v - 1) / (3 * Rinv (slackParam (1 / 2) (lawPotential θ₂)) ^ 2) *
      (1 - acceptProb (triLaw θ₂) θ₂.v) * slackParam (1 / 2) (lawPotential θ₂) <
      slackParam (1 / 2) (lawPotential θ₂) := by
  have hδ : 0 < slackParam (1 / 2) (lawPotential θ₂) :=
    lt_of_lt_of_le (by norm_num) (slackParam_ge (by norm_num) (by norm_num) ψₗ_le)
  have hγ := uStar_lt_gammaStar (by norm_num) (by norm_num) ψₗ_le (by rw [ψₗ_uStar])
  have hv : θ₂.v = 2 := rfl
  have hvγ : θ₂.v ≤ Rinv (slackParam (1 / 2) (lawPotential θ₂)) := by
    rw [hv]; exact (uStar_mem.1.trans hγ).le
  rw [kappa_θ₂]
  exact ⟨stepSize_pos (by rw [hv]; norm_num) (by linarith) (by norm_num) hδ,
    stepSize_lt (by rw [hv]; norm_num) hvγ (by norm_num) hδ⟩

end PreprocessingTest

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.hybrid_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hybrid_feasible

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.slackParam_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slackParam_ge
