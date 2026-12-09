/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.HanesWoolf

/-!
# Numerical instance of the Hanes–Woolf form

At `V = 2` and `KM = 3`, the Michaelis–Menten rate at `s = 1` is `1 / 2` with
`s / v = 2 = 3 / 2 + (1 / 2) * 1`, and at `s = 3` it is `1` with `s / v = 3`.
Both directions of the point-line correspondence hold: `(1, 2)` comes from `s = 1`,
and `(3, 3)` comes from `s = 3`; no point with `x = 0` comes from any substrate
concentration. The line has slope `1 / 2`, vertical intercept `3 / 2` and horizontal
intercept `-3`, and the reciprocal identity `1 / v = 1 / 2 + (3 / 2) * (1 / s)` holds
at both `s = 1` and `s = 3`.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1b; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 6.4; C. S. Hanes, "Studies on plant
amylases: the effect of starch concentration upon the velocity of hydrolysis by the
amylase of germinated barley", Biochemical Journal 26(5) (1932), 1406–1421
(history only).
-/

namespace DomainsTest.Biology.HanesWoolf

open MathlibExt.Biology.Dynamics.MichaelisMenten
open Domains.Biology.Dynamics.HanesWoolf

example :
    (0 < mmRate (2 : ℝ) 3 1 ∧ (1 : ℝ) / mmRate 2 3 1 = 3 / 2 + 1 / 2 * (1 : ℝ)) ∧
    (mmRate (2 : ℝ) 3 1 = 1 / 2) ∧
    ((1 : ℝ) / mmRate 2 3 1 = 2) ∧
    (0 < mmRate (2 : ℝ) 3 3 ∧ (3 : ℝ) / mmRate 2 3 3 = 3 / 2 + 1 / 2 * (3 : ℝ)) ∧
    (mmRate (2 : ℝ) 3 3 = 1) ∧
    ((2 : ℝ) = 3 / 2 + 1 / 2 * (1 : ℝ)) ∧
    (∃ s : ℝ, 0 < s ∧ (3 : ℝ) = s ∧ (3 : ℝ) = s / mmRate 2 3 s) ∧
    (∀ y : ℝ, (∃ s : ℝ, 0 < s ∧ (0 : ℝ) = s ∧ y = s / mmRate 2 3 s) → False) ∧
    ((3 / 2 + 1 / 2 * (3 : ℝ)) - (3 / 2 + 1 / 2 * (1 : ℝ)) = 1 / 2 * ((3 : ℝ) - 1)) ∧
    ((3 : ℝ) / 2 + 1 / 2 * (0 : ℝ) = 3 / 2) ∧
    (∀ x : ℝ, (3 : ℝ) / 2 + 1 / 2 * x = 0 → x = -3) ∧
    ((3 : ℝ) / 2 + 1 / 2 * (-3) = 0) ∧
    ((1 : ℝ) / mmRate 2 3 1 = 1 / 2 + 3 / 2 * (1 / (1 : ℝ))) ∧
    ((1 : ℝ) / mmRate 2 3 3 = 1 / 2 + 3 / 2 * (1 / (3 : ℝ))) := by
  obtain ⟨hpos, hpts, hsal, hy, hx, hrec⟩ :=
    hanesWoolf (2 : ℝ) (3 : ℝ) (by norm_num) (by norm_num)
  have e_v1 : mmRate (2 : ℝ) 3 1 = 1 / 2 := by
    unfold mmRate
    norm_num
  have e_sv1 : (1 : ℝ) / mmRate 2 3 1 = 2 := by
    rw [e_v1]
    norm_num
  have e_v3 : mmRate (2 : ℝ) 3 3 = 1 := by
    unfold mmRate
    norm_num
  have h1 := hpos 1 one_pos
  have h3 := hpos 3 (by norm_num)
  have hfwd := (hpts 1 2).mp ⟨1, one_pos, rfl, e_sv1.symm⟩
  have hline : (3 : ℝ) = 3 / 2 + 1 / 2 * (3 : ℝ) := by norm_num
  have hbwd := (hpts 3 3).mpr ⟨by norm_num, hline⟩
  have hrec1 := hrec 1 one_pos
  have hrec3 := hrec 3 (by norm_num)
  refine ⟨h1, e_v1, e_sv1, h3, e_v3, hfwd.2, hbwd, ?_, hsal 1 3, hy,
    fun x h => (hx x).mp h, (hx (-3)).mpr rfl, hrec1, hrec3⟩
  · intro y hex
    have hcon := (hpts 0 y).mp hex
    norm_num at hcon

end DomainsTest.Biology.HanesWoolf
