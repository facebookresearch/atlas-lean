/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.HelicalMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for relativistic helical motion

Circular helices for charges `1` and `-1`, mass `1 / 2`, limiting speed `2`, and field
`(0, 0, 1)` have squared speed `3`, Lorentz factor `2`, longitudinal velocity `√2`, radius `1`,
and angular frequency `1`. The tests use the conservation, perpendicular rotation, charge-sign
and circular-helix conclusions. A particle moving with nonzero velocity along the field exercises
the straight-line conclusion. Reversing only the charge in the positive-charge trajectory fails
the Lorentz equation.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 29-1, Eq. (29.1), and Section 29-2.
-/

namespace MathlibExtTest.Physics.HelicalMotion

open Matrix Real

private def field : Fin 3 → ℝ := ![0, 0, 1]

private noncomputable def trajectory (q t : ℝ) : Fin 3 → ℝ := ![sin t, q * cos t, √2 * t]

private noncomputable def velocity (q t : ℝ) : Fin 3 → ℝ := ![cos t, -(q * sin t), √2]

private lemma trajectory_smooth (q : ℝ) : ContDiff ℝ 2 (trajectory q) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_sin
  · exact contDiff_const.mul contDiff_cos
  · exact contDiff_const.mul contDiff_id

private lemma trajectory_deriv (q t : ℝ) : HasDerivAt (trajectory q) (velocity q t) t := by
  have hh := (hasFDerivAt_pi.mpr (fun i =>
    (show HasDerivAt (fun s => trajectory q s i)
        (velocity q t i) t from by
      fin_cases i
      · exact hasDerivAt_sin t
      · simpa [trajectory, velocity, mul_neg] using (hasDerivAt_cos t).const_mul q
      · simpa [trajectory, velocity] using
          (hasDerivAt_id t).const_mul (√2)).hasFDerivAt)).hasDerivAt
  simpa using hh

private lemma velocity_deriv (q t : ℝ) :
    HasDerivAt (velocity q) ![-sin t, -(q * cos t), 0] t := by
  have hh := (hasFDerivAt_pi.mpr (fun i =>
    (show HasDerivAt (fun s => velocity q s i)
        (![-sin t, -(q * cos t), 0] i) t from by
      fin_cases i
      · exact hasDerivAt_cos t
      · have h := ((hasDerivAt_sin t).const_mul q).neg
        change HasDerivAt (fun s => -(q * sin s)) (-(q * cos t)) t at h
        exact h
      · exact hasDerivAt_const t (√2)).hasFDerivAt)).hasDerivAt
  simpa using hh

private lemma speed_squared (q t : ℝ) (hq : q ^ 2 = 1) :
    velocity q t ⬝ᵥ velocity q t = 3 := by
  simp only [velocity, vec3_dotProduct, cons_val]
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma gamma_value : ((1 : ℝ) - 3 / 2 ^ 2) ^ (-1 / 2 : ℝ) = 2 := by
  have he : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [he, Real.rpow_neg, ← Real.sqrt_eq_rpow]
  · norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · norm_num

private lemma lorentz_equation (q : ℝ) (hq : q ^ 2 = 1) (t : ℝ) :
    deriv (fun s => ((1 - deriv (trajectory q) s ⬝ᵥ deriv (trajectory q) s / (2 : ℝ) ^ 2) ^
      (-1 / 2 : ℝ) * (1 / 2 : ℝ)) • deriv (trajectory q) s) t =
        q • (deriv (trajectory q) t ⨯₃ field) := by
  have hf : (fun s => ((1 - deriv (trajectory q) s ⬝ᵥ deriv (trajectory q) s / (2 : ℝ) ^ 2) ^
      (-1 / 2 : ℝ) * (1 / 2 : ℝ)) • deriv (trajectory q) s) = velocity q := by
    funext s
    simp only [(trajectory_deriv q s).deriv, speed_squared q s hq, gamma_value]
    norm_num
  rw [hf, (velocity_deriv q t).deriv, (trajectory_deriv q t).deriv]
  ext i
  fin_cases i
  · suffices he : -(sin t) = q * (-(q * sin t)) by
      simpa [velocity, cross_apply, field] using he
    calc
      _ = -(q ^ 2 * sin t) := by rw [hq, one_mul]
      _ = _ := by ring
  · simp [velocity, cross_apply, field]
  · simp [velocity, cross_apply, field]

private lemma circular_case (q : ℝ) (hq : q ^ 2 = 1) :
    (∀ t, √(deriv (trajectory q) t ⬝ᵥ deriv (trajectory q) t) = √3 ∧
      (1 - deriv (trajectory q) t ⬝ᵥ deriv (trajectory q) t / (2 : ℝ) ^ 2) ^
        (-1 / 2 : ℝ) = 2 ∧ deriv (trajectory q) t ⬝ᵥ field = √2) ∧
    (∀ t, deriv (fun s => deriv (trajectory q) s -
      (deriv (trajectory q) s ⬝ᵥ field) • field) t =
        (-q • field) ⨯₃ (deriv (trajectory q) t -
          (deriv (trajectory q) t ⬝ᵥ field) • field)) ∧
    (0 < q → (-q • field) ⬝ᵥ field < 0) ∧
    (q < 0 → 0 < (-q • field) ⬝ᵥ field) ∧
    ∃ xc : Fin 3 → ℝ, ∀ t,
      let r := fun s => trajectory q s - xc - (√2 * s) • field
      r t ⬝ᵥ field = 0 ∧ deriv r t = (-q • field) ⨯₃ r t ∧
        √(r t ⬝ᵥ r t) = 1 ∧ √((-q • field) ⬝ᵥ (-q • field)) = 1 := by
  have hqne : q ≠ 0 := by intro he; simp [he] at hq
  have hB : (field : Fin 3 → ℝ) ≠ 0 := by
    intro he
    have := congrFun he 2
    norm_num [field] at this
  have hspeed (t : ℝ) : deriv (trajectory q) t ⬝ᵥ deriv (trajectory q) t < (2 : ℝ) ^ 2 := by
    rw [(trajectory_deriv q t).deriv, speed_squared q t hq]
    norm_num
  have hh := MathlibExt.Physics.helical_motion hqne (show 0 < (1 / 2 : ℝ) by norm_num)
    (show 0 < (2 : ℝ) by norm_num) field hB (trajectory q)
    (trajectory_smooth q) hspeed (lorentz_equation q hq)
  have hg (t : ℝ) :
      (1 - deriv (trajectory q) t ⬝ᵥ deriv (trajectory q) t / (2 : ℝ) ^ 2) ^ (-1 / 2 : ℝ) = 2 := by
    rw [(trajectory_deriv q t).deriv, speed_squared q t hq, gamma_value]
  have hlong (t : ℝ) : deriv (trajectory q) t ⬝ᵥ field = √2 := by
    simp [(trajectory_deriv q t).deriv, velocity, field]
  have hnB : √((field : Fin 3 → ℝ) ⬝ᵥ field) = 1 := by norm_num [field]
  dsimp only at hh
  simp only [hnB, inv_one, one_smul, hg, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    div_one, hlong] at hh
  have hperp : deriv (trajectory q) 0 - √2 • field ≠ 0 := by
    intro he
    have hh0 := congrFun he 0
    norm_num [(trajectory_deriv q 0).deriv, velocity, field] at hh0
  have hnorm : √((deriv (trajectory q) 0 - √2 • field) ⬝ᵥ
      (deriv (trajectory q) 0 - √2 • field)) = 1 := by
    norm_num [(trajectory_deriv q 0).deriv, velocity, field, dotProduct, Fin.sum_univ_three]
  have habs : |q| = 1 := by
    have hp : (q - 1) * (q + 1) = 0 := by nlinarith [hq]
    have h : q = 1 ∨ q = -1 := by
      rcases mul_eq_zero.mp hp with he | he
      · left; linarith
      · right; linarith
    rcases h with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, hh.2.2.1, hh.2.2.2.1, ?_⟩
  · intro t
    have ht := hh.1 t
    exact ⟨(ht.1.trans (by rw [(trajectory_deriv q 0).deriv, speed_squared q 0 hq])),
      hg t, hlong t⟩
  · simpa only [hlong] using hh.2.1
  · simpa only [one_smul, hnorm, habs, mul_one, div_one] using hh.2.2.2.2.1 hperp

example : ∃ xc : Fin 3 → ℝ, ∀ t,
    let r := fun s => trajectory 1 s - xc - (√2 * s) • field
    r t ⬝ᵥ field = 0 ∧ deriv r t = (-(1 : ℝ) • field) ⨯₃ r t ∧
      √(r t ⬝ᵥ r t) = 1 ∧ √((-(1 : ℝ) • field) ⬝ᵥ (-(1 : ℝ) • field)) = 1 :=
  (circular_case 1 (by norm_num)).2.2.2.2

example : ∃ xc : Fin 3 → ℝ, ∀ t,
    let r := fun s => trajectory (-1) s - xc - (√2 * s) • field
    r t ⬝ᵥ field = 0 ∧ deriv r t = (-(-1 : ℝ) • field) ⨯₃ r t ∧
      √(r t ⬝ᵥ r t) = 1 ∧ √((-(-1 : ℝ) • field) ⬝ᵥ (-(-1 : ℝ) • field)) = 1 :=
  (circular_case (-1) (by norm_num)).2.2.2.2

example : (-(1 : ℝ) • field) ⬝ᵥ field < 0 :=
  (circular_case 1 (by norm_num)).2.2.1 (by norm_num)

example : 0 < (-(-1 : ℝ) • field) ⬝ᵥ field :=
  (circular_case (-1) (by norm_num)).2.2.2.1 (by norm_num)

example : ∀ t : ℝ, t • field = (0 : ℝ) • field + (1 * t) • field := by
  let x : ℝ → Fin 3 → ℝ := fun s => s • field
  have hd (t : ℝ) : HasDerivAt x field t := by
    simpa using (hasDerivAt_id t).smul_const field
  have hB : field ≠ 0 := by
    intro he
    have := congrFun he 2
    norm_num [field] at this
  have hx : ContDiff ℝ 2 x := contDiff_id.smul_const field
  have hv (t : ℝ) : deriv x t ⬝ᵥ deriv x t < (2 : ℝ) ^ 2 := by
    norm_num [(hd t).deriv, field]
  have hl (t : ℝ) : deriv (fun s =>
      ((1 - deriv x s ⬝ᵥ deriv x s / (2 : ℝ) ^ 2) ^ (-1 / 2 : ℝ) * (1 : ℝ)) •
        deriv x s) t = (1 : ℝ) • (deriv x t ⨯₃ field) := by
    simp only [(hd _).deriv]
    simp
  have hh := MathlibExt.Physics.helical_motion (show (1 : ℝ) ≠ 0 by norm_num)
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num)
    field hB x hx hv hl
  have hn : √(field ⬝ᵥ field) = 1 := by norm_num [field]
  dsimp only at hh
  simp only [hn, inv_one, one_smul, (hd _).deriv] at hh
  have hb : field ⬝ᵥ field = 1 := by norm_num [field]
  simpa only [hb, one_smul, sub_self, x] using hh.2.2.2.2.2 (by rw [hb, one_smul, sub_self])

example : ¬ (∀ t, deriv (fun s =>
    ((1 - deriv (trajectory 1) s ⬝ᵥ deriv (trajectory 1) s / (2 : ℝ) ^ 2) ^
      (-1 / 2 : ℝ) * (1 / 2 : ℝ)) • deriv (trajectory 1) s) t =
        (-1 : ℝ) • (deriv (trajectory 1) t ⨯₃ field)) := by
  intro hwrong
  have hright := lorentz_equation 1 (by norm_num) 0
  have he := hright.symm.trans (hwrong 0)
  have he1 := congrFun he 1
  norm_num [(trajectory_deriv 1 0).deriv, velocity, field, cross_apply] at he1

end MathlibExtTest.Physics.HelicalMotion
