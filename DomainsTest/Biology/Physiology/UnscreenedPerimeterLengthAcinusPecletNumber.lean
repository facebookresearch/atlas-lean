/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.UnscreenedPerimeterLengthAcinusPecletNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for unscreened perimeter length and acinus Péclet number

A non-degenerate instance (`D_air = 2`, `β = 3`, `D_water = 5`, `τ = 7`,
`U Z = Z + 1`, `Z = 2 < Z_max = 5`, `ductLength = 11`) exercising all four
conclusions of `unscreened_perimeter_length_and_acinus_peclet_number`: the
membrane permeability (`15 / 7`), the definitional perimeter length, the
closed-form perimeter length (`14 / 15`) and the acinus Péclet number
(`99 / 2`), each in closed numerical form, plus a corollary combining the
definitional perimeter length with the computed permeability.

Source: B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too
small: A physical scale for the design of the mammalian pulmonary acinus",
Proceedings of the National Academy of Sciences 99(16) (2002), 10411–10416,
https://doi.org/10.1073/pnas.122352499, sections "The Phenomenon of Diffusion
Screening in Acinar Airways" and "The Acinus Peclet Number and the Allometric
Behavior of the Metabolic Rates".
-/

namespace DomainsTest.Biology.UnscreenedPerimeterLengthAcinusPecletNumber

open WantedExt.Biology.UnscreenedPerimeterLengthAcinusPecletNumberWanted

/-- Mean air velocity of the test instance, `U Z = Z + 1`. -/
private def U0 : ℕ → ℝ := fun Z => (Z : ℝ) + 1

/-- Nonnegativity of the test velocity at generation `2`. -/
private theorem hU0 : 0 ≤ U0 2 := by
  unfold U0
  norm_num

/-- The theorem applied to the test instance. -/
private theorem inst :
    membranePermeability 3 5 7 = 3 * 5 / 7 ∧
    unscreenedPerimeterLength 2 3 5 7 =
      2 / membranePermeability 3 5 7 ∧
    unscreenedPerimeterLength 2 3 5 7 = 2 * 7 / (3 * 5) ∧
    acinusPecletNumber 2 U0 2 5 11 =
      U0 2 * (((5 - 2 : ℕ)) : ℝ) * 11 / 2 :=
  unscreened_perimeter_length_and_acinus_peclet_number
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hU0 (by norm_num)

/-- Membrane permeability of the test instance in closed form. -/
private theorem mem_perm_closed : membranePermeability 3 5 7 = 15 / 7 := by
  rw [inst.1]
  norm_num

/-- Definitional perimeter length of the test instance. -/
private theorem perim_unfold :
    unscreenedPerimeterLength 2 3 5 7 = 2 / membranePermeability 3 5 7 :=
  inst.2.1

/-- Closed-form perimeter length of the test instance. -/
private theorem perim_closed : unscreenedPerimeterLength 2 3 5 7 = 14 / 15 := by
  rw [inst.2.2.1]
  norm_num

/-- Velocity value of the test instance at generation `2`. -/
private theorem hU0_2 : U0 2 = 3 := by
  unfold U0
  norm_num

/-- Acinus Péclet number of the test instance in closed form. -/
private theorem peclet_closed : acinusPecletNumber 2 U0 2 5 11 = 99 / 2 := by
  rw [inst.2.2.2, hU0_2]
  norm_num

/-- Perimeter length through the computed permeability. -/
private theorem perim_via_perm :
    unscreenedPerimeterLength 2 3 5 7 = 2 / (15 / 7) := by
  rw [perim_unfold, mem_perm_closed]

end DomainsTest.Biology.UnscreenedPerimeterLengthAcinusPecletNumber
