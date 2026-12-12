/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.EadieHofstee
import Mathlib.Topology.Constructions.SumProd

/-!
# Eadie–Hofstee form at `V = 6` and `KM = 2`

For `V = 6` and `KM = 2`, `v(s) = 6 * s / (2 + s)` takes the values `v(1) = 2` and
`v(3) = 18 / 5`, with `v(1) / 1 = 2` and `v(3) / 3 = 6 / 5`. This file checks every conclusion
of `Domains.Biology.EadieHofstee.mmRate_eadieHofstee` on this instance: the
Eadie–Hofstee identity `v(s) = 6 - 2 * (v(s) / s)` at `s = 1` and `s = 3`; the segment
description, with `(2, 2)` attained at `s = 1`, `(1, 4)` attained at `s = 4` through the reverse
direction, and the endpoint `x = V / KM = 3` unattained; the strict decrease
`v(3) / 3 < v(1) / 1` of `v(s) / s` and the strict increase `v(1) < v(3)` of `v(s)` from `s = 1`
to `s = 3`; the component limits `v(s) / s → 3` as `s → 0⁺` and `v(s) → 6` as `s → ∞`; the slope
`deriv (6 - 2 * ·) 0 = -2`; the vertical intercept `6 - 2 * 0 = 6`; and the horizontal intercept
`3 = 6 / 2` with `6 - 2 * 3 = 0`.

Source: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1a,
https://www.jbc.org/article/S0021-9258(17)45254-9/pdf.
See also B. H. J. Hofstee, Science 116 (1952), 329, cited there for this plot.
-/

namespace DomainsTest.Biology.EadieHofstee

open Filter Topology Set
open Domains.Biology.EadieHofstee
open MathlibExt.Biology.Dynamics.MichaelisMenten

example :
    (mmRate 6 2 1 = 2) ∧
    (mmRate 6 2 1 / 1 = 2) ∧
    (mmRate 6 2 1 = 6 - 2 * (mmRate 6 2 1 / 1)) ∧
    (mmRate 6 2 3 = 18 / 5) ∧
    (mmRate 6 2 3 / 3 = 6 / 5) ∧
    (mmRate 6 2 3 = 6 - 2 * (mmRate 6 2 3 / 3)) ∧
    ((2 : ℝ) < 6 / 2) ∧
    (∃ s : ℝ, 0 < s ∧ (1 : ℝ) = mmRate 6 2 s / s ∧ (4 : ℝ) = mmRate 6 2 s) ∧
    (∀ y : ℝ, (∃ s : ℝ, 0 < s ∧ (3 : ℝ) = mmRate 6 2 s / s ∧ y = mmRate 6 2 s) → False) ∧
    (mmRate 6 2 3 / 3 < mmRate 6 2 1 / 1) ∧
    (mmRate 6 2 1 < mmRate 6 2 3) ∧
    Tendsto (fun s : ℝ => mmRate 6 2 s / s) (nhdsWithin 0 (Ioi 0)) (𝓝 3) ∧
    Tendsto (fun s : ℝ => mmRate 6 2 s) atTop (𝓝 6) ∧
    (deriv (fun x : ℝ => 6 - 2 * x) 0 = -2) ∧
    ((6 : ℝ) - 2 * 0 = 6) ∧
    ((3 : ℝ) = 6 / 2) ∧
    ((6 : ℝ) - 2 * 3 = 0) := by
  have hV : (0 : ℝ) < 6 := by norm_num
  have hK : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hid, hrange, hanti, hmono, hlim0, hlimT, hslope, hyint, hxint⟩ :=
    mmRate_eadieHofstee 6 2 hV hK
  have e_v1 : mmRate 6 2 1 = 2 := by
    unfold mmRate
    norm_num
  have e_d1 : mmRate 6 2 1 / 1 = 2 := by
    rw [e_v1]
    norm_num
  have e_v3 : mmRate 6 2 3 = 18 / 5 := by
    unfold mmRate
    norm_num
  have e_d3 : mmRate 6 2 3 / 3 = 6 / 5 := by
    rw [e_v3]
    norm_num
  have hid1 := hid 1 (by norm_num)
  have hid3 := hid 3 (by norm_num)
  have hseg := (hrange 2 2).mp ⟨1, by norm_num, e_d1.symm, e_v1.symm⟩
  have m1 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr (by norm_num)
  have m3 : (3 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr (by norm_num)
  have h13 : (1 : ℝ) < 3 := by norm_num
  have hrev : ∃ s : ℝ, 0 < s ∧ (1 : ℝ) = mmRate 6 2 s / s ∧ (4 : ℝ) = mmRate 6 2 s :=
    (hrange 1 4).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hanti13 : mmRate 6 2 3 / 3 < mmRate 6 2 1 / 1 := hanti m1 m3 h13
  have hmono13 : mmRate 6 2 1 < mmRate 6 2 3 := hmono m1 m3 h13
  have hfst : Tendsto (fun s : ℝ => mmRate 6 2 s / s) (nhdsWithin 0 (Ioi 0)) (𝓝 (6 / 2)) :=
    (continuous_fst.tendsto _).comp hlim0
  have h23 : (6 : ℝ) / 2 = 3 := by norm_num
  rw [h23] at hfst
  have hsnd : Tendsto (fun s : ℝ => mmRate 6 2 s) atTop (𝓝 6) :=
    (continuous_snd.tendsto _).comp hlimT
  have hderiv : deriv (fun x : ℝ => 6 - 2 * x) 0 = -2 := (hslope 0).deriv
  have hx3 := hxint 3
  refine ⟨e_v1, e_d1, hid1, e_v3, e_d3, hid3, hseg.2.2, hrev, ?_, hanti13, hmono13, hfst, hsnd,
    hderiv, hyint, hx3.mp (by norm_num), hx3.mpr (by norm_num)⟩
  · intro y hex
    have hcon := (hrange 3 y).mp hex
    norm_num at hcon

end DomainsTest.Biology.EadieHofstee
