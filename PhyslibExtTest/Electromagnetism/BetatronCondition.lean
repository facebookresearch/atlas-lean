/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.BetatronCondition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the betatron two-to-one condition

A magnetic field varying in radius and time gives a circular orbit at radius one.
The tests cover the induced-field identity at the endpoints and interior, radial-force
balance with nonzero velocity, and failures due to initial momentum or field increments.
A zero-velocity example demonstrates the need for the velocity hypothesis.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-3, Eqs. (17.4)–(17.12).
-/

open Set Filter Topology

namespace MathlibExtTest.Physics.BetatronCondition

private def B (r t : ℝ) : ℝ := (3 - 2 * r ^ 2) * (1 + t)

private noncomputable def E (r _t : ℝ) : ℝ := (-3 * r + r ^ 3) / 2

private noncomputable def Bav (r t : ℝ) : ℝ := 2 / r ^ 2 * ∫ s in (0 : ℝ)..r, s * B s t

private theorem magnetic_smooth :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => B z.1 z.2) (Ici 0 ×ˢ Icc 0 1) := by
  unfold B
  fun_prop

private theorem electric_smooth :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ => E z.1 z.2) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold E
  fun_prop

private theorem faraday : ∀ r : ℝ, 0 < r → ∀ t ∈ Icc (0 : ℝ) 1,
    1 / r * deriv (fun s => s * E s t) r = -derivWithin (B r) (Icc 0 1) t := by
  intro r hr t ht
  have he : HasDerivAt (fun s => E s t) ((-3 + 3 * r ^ 2) / 2) r := by
    convert (((hasDerivAt_id r).const_mul (-3)).add ((hasDerivAt_id r).pow 3)).div_const 2
      using 1
    · ext s
      simp only [E, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [Nat.cast_ofNat, id_eq, mul_one]
  have hb : HasDerivWithinAt (fun u => B r u) (3 - 2 * r ^ 2) (Icc 0 1) t := by
    simpa only [B, Pi.add_apply, id_eq, mul_one, zero_add] using
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul
        (3 - 2 * r ^ 2)).hasDerivWithinAt
  have he' : HasDerivAt (fun s => s * E s t)
      (E r t + r * ((-3 + 3 * r ^ 2) / 2)) r := by
    have hd := (hasDerivAt_id r).mul he
    change HasDerivAt (fun s : ℝ => s * E s t)
      (1 * E r t + r * ((-3 + 3 * r ^ 2) / 2)) r at hd
    simpa only [one_mul] using hd
  rw [he'.deriv, hb.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
  dsimp only [E]
  field_simp [ne_of_gt hr]
  ring

private theorem axis : ∀ t ∈ Icc (0 : ℝ) 1,
    Tendsto (fun r => r * E r t) (𝓝[>] 0) (𝓝 0) := by
  intro t _ht
  have hc : Continuous (fun r => r * E r t) := by unfold E; fun_prop
  simpa only [E, mul_zero, zero_mul, zero_pow (by decide : 3 ≠ 0), sub_zero, zero_div]
    using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private theorem mean_field {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Bav r t = (3 - r ^ 2) * (1 + t) := by
  have hi : (∫ s in (0 : ℝ)..r, s * B s t) =
      (1 + t) * (3 * (r ^ 2 / 2) - 2 * (r ^ 4 / 4)) := by
    calc
      (∫ s in (0 : ℝ)..r, s * B s t) =
          ∫ s in (0 : ℝ)..r, (1 + t) * (3 * s - 2 * s ^ 3) := by
            apply intervalIntegral.integral_congr
            intro s _hs
            unfold B
            ring
      _ = (1 + t) * (3 * (r ^ 2 / 2) - 2 * (r ^ 4 / 4)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
        · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          rw [integral_id, integral_pow]
          norm_num
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
  dsimp only [Bav]
  rw [hi]
  field_simp [ne_of_gt hr]
  ring

private theorem momentum_law (c : ℝ) : ∀ t ∈ Icc (0 : ℝ) 1,
    derivWithin (fun u => c - u) (Icc 0 1) t = (1 : ℝ) * E 1 t := by
  intro t ht
  have hd : HasDerivWithinAt (fun u => c - u) (-1) (Icc 0 1) t := by
    have hd := ((hasDerivAt_const t c).sub (hasDerivAt_id t)).hasDerivWithinAt (s := Icc 0 1)
    change HasDerivWithinAt (fun u : ℝ => c - u) (0 - 1) (Icc 0 1) t at hd
    simpa only [zero_sub] using hd
  rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
  norm_num [E]

private theorem induced_derivative (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (Bav 1) (Icc 0 1) t = 2 := by
  have h := (MathlibExt.Physics.betatron_condition (by norm_num) B E
    magnetic_smooth electric_smooth faraday axis).1 1 (by norm_num) t ht
  change E 1 t = -(1 / 2) * derivWithin (Bav 1) (Icc 0 1) t at h
  norm_num [E] at h
  linarith

example : derivWithin (Bav 1) (Icc 0 1) 0 = 2 :=
  induced_derivative 0 (by norm_num)

example : derivWithin (Bav 1) (Icc 0 1) (1 / 2) = 2 :=
  induced_derivative (1 / 2) (by norm_num)

example : derivWithin (Bav 1) (Icc 0 1) 1 = 2 :=
  induced_derivative 1 (by norm_num)

example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (-(fun u : ℝ => -1 - u) t * 3 / 1 = 1 * 3 * B 1 t) := by
  have h := (MathlibExt.Physics.betatron_condition (by norm_num) B E
    magnetic_smooth electric_smooth faraday axis).2 1 1 (fun u => -1 - u)
    (by norm_num) (by norm_num) (by fun_prop) (momentum_law (-1))
  apply (h.1 t ht 3 (by norm_num)).mpr
  simp only [B]
  ring

private theorem increments : ∀ t ∈ Icc (0 : ℝ) 1,
    B 1 t - B 1 0 = 1 / 2 * (Bav 1 t - Bav 1 0) := by
  intro t _ht
  rw [mean_field (by norm_num), mean_field (by norm_num)]
  unfold B
  ring

example : ∀ t ∈ Icc (0 : ℝ) 1, (-1 - t) = -1 * 1 * B 1 t := by
  have h := (MathlibExt.Physics.betatron_condition (by norm_num) B E
    magnetic_smooth electric_smooth faraday axis).2 1 1 (fun u => -1 - u)
    (by norm_num) (by norm_num) (by fun_prop) (momentum_law (-1))
  exact h.2.mpr ⟨by norm_num [B], increments⟩

example : (∀ t ∈ Icc (0 : ℝ) 1, B 1 t - B 1 0 = 1 / 2 * (Bav 1 t - Bav 1 0)) ∧
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, (5 - t) = -1 * 1 * B 1 t) := by
  refine ⟨increments, ?_⟩
  have h := (MathlibExt.Physics.betatron_condition (by norm_num) B E
    magnetic_smooth electric_smooth faraday axis).2 1 1 (fun u => 5 - u)
    (by norm_num) (by norm_num) (by fun_prop) (momentum_law 5)
  intro hp
  have h0 := (h.2.mp hp).1
  norm_num [B] at h0

example : ¬ (-(5 - (1 : ℝ)) * 3 / 1 = 1 * 3 * B 1 1) := by
  have h := (MathlibExt.Physics.betatron_condition (by norm_num) B E
    magnetic_smooth electric_smooth faraday axis).2 1 1 (fun u => 5 - u)
    (by norm_num) (by norm_num) (by fun_prop) (momentum_law 5)
  intro hf
  have hp := (h.1 1 (by norm_num) 3 (by norm_num)).mp hf
  norm_num [B] at hp

example : (10 + (0 : ℝ) = -1 * 2 * B 2 0) ∧
    ¬ (∀ t ∈ Icc (0 : ℝ) 1, (10 + t) = -1 * 2 * B 2 t) := by
  constructor
  · norm_num [B]
  · have htang : ∀ t ∈ Icc (0 : ℝ) 1,
        derivWithin (fun u => 10 + u) (Icc 0 1) t = (1 : ℝ) * E 2 t := by
      intro t ht
      have hd : HasDerivWithinAt (fun u => 10 + u) 1 (Icc 0 1) t := by
        have hd := ((hasDerivAt_const t (10 : ℝ)).add (hasDerivAt_id t)).hasDerivWithinAt
          (s := Icc 0 1)
        change HasDerivWithinAt (fun u : ℝ => 10 + u) (0 + 1) (Icc 0 1) t at hd
        simpa only [zero_add] using hd
      rw [hd.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
      norm_num [E]
    have h := (MathlibExt.Physics.betatron_condition (by norm_num) B E
      magnetic_smooth electric_smooth faraday axis).2 2 1 (fun u => 10 + u)
      (by norm_num) (by norm_num) (by fun_prop) htang
    intro hp
    have h1 := (h.2.mp hp).2 1 (by norm_num)
    change B 2 1 - B 2 0 = 1 / 2 * (Bav 2 1 - Bav 2 0) at h1
    rw [mean_field (by norm_num), mean_field (by norm_num)] at h1
    norm_num [B] at h1

example : (-(0 : ℝ) * 0 / 1 = 1 * 0 * B 1 0) ∧ (0 : ℝ) ≠ -1 * 1 * B 1 0 := by
  norm_num [B]

end MathlibExtTest.Physics.BetatronCondition
