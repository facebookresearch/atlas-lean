/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gouy–Chapman potential–parameter–charge bridge

The functions `Φ₀ ↦ tanh (Φ₀ / 4)` and `g ↦ 4g / (1 - g²)` give bijections from `ℝ` to
`(-1, 1)` and from `(-1, 1)` to `ℝ`, respectively, with a logarithmic inverse for the first
and a square-root inverse for the second. Their composition is `Φ₀ ↦ 2 sinh (Φ₀ / 2)`.

## References

* Andrei Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (2021), §6.7,
  “Ion Distributions Near a Charged Interface,” subsection “Gouy–Chapman Model,”
  <https://chem.libretexts.org/@go/page/294298>. The surface-potential relation comes from
  the profile at the surface. The two-sided inverses, signed charge formula, and composition
  are algebraic consequences in reduced variables, not a formalization of the differential equation.
-/

namespace MathlibExt.Biology.Biophysics.GouyChapmanWanted

open Set

/-- **The potential–`g`–charge bridge** (Tokmakoff, Section 6.7, made two-sided): `Φ₀ ↦ tanh(Φ₀/4)`
maps `ℝ` into `(-1, 1)` with two-sided inverse `g ↦ 2 ln((1 + g)/(1 - g))` (`= 4 artanh g`);
`g ↦ 4g/(1 - g²)` maps `(-1, 1)` onto `ℝ` with two-sided inverse `h ↦ h/(2 + √(4 + h²))`, which
maps `ℝ` into `(-1, 1)`; and `4 tanh(Φ₀/4)/(1 - tanh²(Φ₀/4)) = 2 sinh(Φ₀/2)` for every real `Φ₀`.

Source: Tokmakoff, Section 6.7. -/
public theorem potential_g_charge_bridge :
    (∀ Φ₀ : ℝ, Real.tanh (Φ₀ / 4) ∈ Ioo (-1) 1 ∧
        2 * Real.log ((1 + Real.tanh (Φ₀ / 4)) / (1 - Real.tanh (Φ₀ / 4))) = Φ₀) ∧
      (∀ g ∈ Ioo (-1 : ℝ) 1, Real.tanh (2 * Real.log ((1 + g) / (1 - g)) / 4) = g) ∧
      (∀ h : ℝ, h / (2 + Real.sqrt (4 + h ^ 2)) ∈ Ioo (-1) 1 ∧
        4 * (h / (2 + Real.sqrt (4 + h ^ 2))) / (1 - (h / (2 + Real.sqrt (4 + h ^ 2))) ^ 2) = h) ∧
      (∀ g ∈ Ioo (-1 : ℝ) 1, 4 * g / (1 - g ^ 2) / (2 + Real.sqrt (4 + (4 * g / (1 - g ^ 2)) ^ 2))
        = g) ∧
      ∀ Φ₀ : ℝ, 4 * Real.tanh (Φ₀ / 4) / (1 - Real.tanh (Φ₀ / 4) ^ 2) = 2 * Real.sinh (Φ₀ / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Φ₀
    have hg : Real.tanh (Φ₀ / 4) ∈ Ioo (-1) 1 := abs_lt.mp (Real.abs_tanh_lt_one _)
    refine ⟨hg, ?_⟩
    have hlog := Real.artanh_eq_half_log (mem_Icc_of_Ioo hg)
    rw [Real.artanh_tanh] at hlog
    linarith only [hlog]
  · intro g hg
    have harg : 2 * Real.log ((1 + g) / (1 - g)) / 4 = Real.artanh g := by
      rw [Real.artanh_eq_half_log (mem_Icc_of_Ioo hg)]
      ring
    rw [harg, Real.tanh_artanh hg]
  · intro h
    set d := 2 + Real.sqrt (4 + h ^ 2)
    have hd : 0 < d := by positivity
    have habs : |h| < Real.sqrt (4 + h ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      rw [sq_abs]
      linarith
    refine ⟨abs_lt.mp ?_, ?_⟩
    · rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd, one_mul]
      change |h| < 2 + Real.sqrt (4 + h ^ 2)
      linarith only [habs]
    · have hs : Real.sqrt (4 + h ^ 2) ^ 2 = 4 + h ^ 2 := Real.sq_sqrt (by positivity)
      have hfactor : d ^ 2 - h ^ 2 = 4 * d := by
        dsimp [d]
        nlinarith only [hs]
      have hden : 1 - (h / d) ^ 2 = 4 / d := by
        field_simp [hd.ne']
        nlinarith only [hfactor]
      rw [hden]
      field_simp [hd.ne']
  · intro g hg
    have hq : 0 < 1 - g ^ 2 :=
      sub_pos.mpr ((sq_lt_one_iff_abs_lt_one g).2 (abs_lt.mpr hg))
    have hs : Real.sqrt (4 + (4 * g / (1 - g ^ 2)) ^ 2) = 2 * (1 + g ^ 2) / (1 - g ^ 2) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      field_simp [hq.ne']
      ring
    rw [hs]
    apply (div_eq_iff (by positivity)).2
    field_simp [hq.ne']
    ring
  · intro Φ₀
    rw [show Φ₀ / 2 = 2 * (Φ₀ / 4) by ring, Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
    set x := Φ₀ / 4
    have hc : 0 < Real.cosh x := Real.cosh_pos x
    have hden : 1 - (Real.sinh x / Real.cosh x) ^ 2 = 1 / Real.cosh x ^ 2 := by
      field_simp [hc.ne']
      linarith only [Real.cosh_sq_sub_sinh_sq x]
    rw [hden]
    field_simp [hc.ne']
    ring

end MathlibExt.Biology.Biophysics.GouyChapmanWanted
