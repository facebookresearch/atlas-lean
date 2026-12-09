/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.LaneEmden
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the Lane–Emden equation

The positive index-five solution `(1 + ξ² / 3)^(-1/2)` gives hydrostatic equilibrium
and a strictly positive mass at an interior point.

Sources: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), Section 4.1, Eqs. (4.1)–(4.7) and (4.12); MIT OpenCourseWare 8.284 *Modern Astrophysics*
(2006), sessions 9 and 11.

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter1-4.pdf
-/

open Real Set MeasureTheory

namespace MathlibExtTest.Physics.LaneEmden

private noncomputable def profile (x : ℝ) : ℝ := (1 + x ^ 2 / 3) ^ (-(1 / 2 : ℝ))

private lemma base_pos (x : ℝ) : 0 < 1 + x ^ 2 / 3 := by positivity

private lemma profile_hasDerivAt (x : ℝ) :
    HasDerivAt profile (-x / 3 * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ))) x := by
  have hb : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3) (2 * x / 3) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).pow 2).div_const 3)
    change HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3) (0 + 2 * x ^ (2 - 1) * 1 / 3) x at h
    exact h.congr_deriv (by norm_num)
  have h : HasDerivAt profile ((2 * x / 3) * (-(1 / 2 : ℝ)) *
      (1 + x ^ 2 / 3) ^ (-(1 / 2 : ℝ) - 1)) x :=
    hb.rpow_const (Or.inl (base_pos x).ne')
  apply h.congr_deriv
  norm_num
  ring

private lemma profile_contDiff : ContDiff ℝ 2 profile := by
  exact (contDiff_const.add ((contDiff_id.pow 2).div_const 3)).rpow_const_of_ne
    (fun x => (base_pos x).ne')

private lemma profile_lane (x : ℝ) (hx : 0 < x) :
    1 / x ^ 2 * deriv (fun s => s ^ 2 * deriv profile s) x = -profile x ^ (5 : ℝ) := by
  have he : deriv profile = fun s => -s / 3 * (1 + s ^ 2 / 3) ^ (-(3 / 2 : ℝ)) :=
    funext fun s => (profile_hasDerivAt s).deriv
  have hb : HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3) (2 * x / 3) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_id x).pow 2).div_const 3)
    change HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 3) (0 + 2 * x ^ (2 - 1) * 1 / 3) x at h
    exact h.congr_deriv (by norm_num)
  have hd : HasDerivAt (fun s : ℝ => -(s ^ 3 / 3) * (1 + s ^ 2 / 3) ^ (-(3 / 2 : ℝ)))
      (-x ^ 2 * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ)) +
        x ^ 4 / 3 * (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ))) x := by
    convert (((hasDerivAt_id x).pow 3).div_const 3).neg.mul
      (hb.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (base_pos x).ne')) using 1
    · funext s
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
    · simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
      norm_num
      ring
  have hf : HasDerivAt (fun s => s ^ 2 * deriv profile s)
      (-x ^ 2 * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ)) +
        x ^ 4 / 3 * (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ))) x := by
    rw [he]
    convert hd using 1
    funext s
    ring
  rw [hf.deriv]
  dsimp only [profile]
  rw [← rpow_mul (base_pos x).le]
  have hp : (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ)) =
      (1 + x ^ 2 / 3) * (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ)) := by
    calc
      _ = (1 + x ^ 2 / 3) ^ (1 + -(5 / 2 : ℝ)) := by norm_num
      _ = (1 + x ^ 2 / 3) ^ (1 : ℝ) * (1 + x ^ 2 / 3) ^ (-(5 / 2 : ℝ)) :=
        rpow_add (base_pos x) _ _
      _ = _ := by rw [rpow_one]
  rw [hp]
  norm_num
  field_simp [hx.ne']
  ring

private lemma profile_initial : profile 0 = 1 ∧ derivWithin profile (Ici 0) 0 = 0 := by
  constructor
  · simp [profile]
  · rw [(profile_hasDerivAt 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
    simp

private lemma profile_conditions :
    (∀ x ∈ Ioo 0 2, 1 / x ^ 2 * deriv (fun s => s ^ 2 * deriv profile s) x =
      -profile x ^ (5 : ℝ)) ∧ profile 0 = 1 ∧ derivWithin profile (Ici 0) 0 = 0 :=
  ⟨fun x hx => profile_lane x hx.1, profile_initial⟩

private noncomputable def lengthScale : ℝ :=
  √((5 + 1) * 2 * (3 : ℝ) ^ (1 / (5 : ℝ) - 1) / (4 * π * 4))

private noncomputable def density (r : ℝ) : ℝ := 3 * profile (r / lengthScale) ^ (5 : ℝ)

private noncomputable def pressure (r : ℝ) : ℝ := 2 * density r ^ (1 + 1 / (5 : ℝ))

private noncomputable def mass (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * density s

private lemma specialization :
    ((∀ r ∈ Ioo 0 (lengthScale * 2), deriv pressure r = -4 * mass r * density r / r ^ 2) ∧
        density 0 = 3 ∧ derivWithin density (Ici 0) 0 = 0 ↔
      (∀ x ∈ Ioo 0 2, 1 / x ^ 2 * deriv (fun s => s ^ 2 * deriv profile s) x =
        -profile x ^ (5 : ℝ)) ∧ profile 0 = 1 ∧ derivWithin profile (Ici 0) 0 = 0) ∧
    (((∀ x ∈ Ioo 0 2, 1 / x ^ 2 * deriv (fun s => s ^ 2 * deriv profile s) x =
      -profile x ^ (5 : ℝ)) ∧ profile 0 = 1 ∧ derivWithin profile (Ici 0) 0 = 0) →
      ∀ x ∈ Ioo 0 2, mass (lengthScale * x) =
        -4 * π * lengthScale ^ 3 * 3 * x ^ 2 * deriv profile x) := by
  exact MathlibExt.Physics.laneEmden_equation (n := 5) (K := 2) (G := 4) (ρc := 3) (ξ₁ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) profile
    (fun x _ => rpow_pos_of_pos (base_pos x) _) (profile_contDiff.of_le (by norm_num)).contDiffOn
    profile_contDiff.contDiffOn

example : (∀ r ∈ Ioo 0 (lengthScale * 2), deriv pressure r = -4 * mass r * density r / r ^ 2) ∧
    density 0 = 3 ∧ derivWithin density (Ici 0) 0 = 0 :=
  specialization.1.mpr profile_conditions

example : mass lengthScale = 4 * π * lengthScale ^ 3 * (4 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hm := specialization.2 profile_conditions 1 (by norm_num)
  rw [(profile_hasDerivAt 1).deriv] at hm
  norm_num at hm
  convert hm using 1; ring

example : 0 < mass lengthScale := by
  have hm := specialization.2 profile_conditions 1 (by norm_num)
  have hα : 0 < lengthScale := by dsimp only [lengthScale]; positivity
  rw [(profile_hasDerivAt 1).deriv] at hm
  norm_num at hm
  rw [hm]
  positivity

example : deriv (fun s => s ^ 2 * deriv profile s) 1 < 0 := by
  have hh := specialization.1.mpr profile_conditions
  have ht := (specialization.1.mp hh).1 1 (by norm_num)
  norm_num at ht
  rw [ht]
  have hp : 0 < profile 1 := rpow_pos_of_pos (base_pos 1) _
  exact neg_neg_of_pos (pow_pos hp 5)

end MathlibExtTest.Physics.LaneEmden
