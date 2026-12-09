/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.BohrCircularOrbits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bohr circular-orbit checks

## i. Overview

Consumers of `PhyslibExt.Physics.bohr_circular_orbits` at the second principal level
with mass `2`, reduced Planck constant `3`, and coupling `5`, an SI substitution with
non-unit parameters, and the first excited level of a three-dimensional hydrogen-like atom.

## ii. Main results

No named declarations are introduced. The examples check energy relations, uniqueness,
frequency, quantized energy, both directions of the binding-energy rule, SI formulas,
and both hydrogen-level identifications.

## iii. References

N. Bohr, "On the constitution of atoms and molecules", Philosophical Magazine,
Series 6, 26 (1913), 1–25, Part I, Section 1, pp. 3 and 5, Eqs. (2)–(3), and Section 3,
p. 15. https://doi.org/10.1080/14786441308634955
-/

public section

namespace PhyslibExtTest.Chemistry.BohrCircularOrbits

open PhyslibExt.Physics PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

example : -5 / (18 / 5 : ℝ) = -2 * (25 / 36) ∧
    -(25 / 36 + -5 / (18 / 5 : ℝ)) = 25 / 36 ∧ 0 < (25 / 36 : ℝ) := by
  have h := (bohr_circular_orbits (m := 2) (hbar := 3) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)).1 (18 / 5) (5 / 6)
    (by norm_num)
  convert h using 1 <;> norm_num

example (r v : ℝ) :
    ((0 < r ∧ 0 < v ∧ 2 * v ^ 2 / r = 5 / r ^ 2) ∧ 2 * v * r = 6) ↔
      (r = 18 / 5 ∧ v = 5 / 6) := by
  convert ((bohr_circular_orbits (m := 2) (hbar := 3) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)).2.1 (2 : ℕ+)).1 r v using 1 <;> norm_num

example : (5 / 6 : ℝ) / (2 * Real.pi * (18 / 5)) = 25 / (216 * Real.pi) := by
  have h := ((bohr_circular_orbits (m := 2) (hbar := 3) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)).2.1 (2 : ℕ+)).2.1
  convert h using 1 <;> norm_num
  field_simp
  ring

example : 2 * (5 / 6 : ℝ) ^ 2 / 2 + -5 / (18 / 5) = -25 / 36 := by
  convert ((bohr_circular_orbits (m := 2) (hbar := 3) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)).2.1 (2 : ℕ+)).2.2 using 1 <;> norm_num

example (r v : ℝ) (hc : 0 < r ∧ 0 < v ∧ 2 * v ^ 2 / r = 5 / r ^ 2) :
    2 * v * r = 6 ↔ -(v ^ 2 - 5 / r) =
      6 * Real.pi * (v / (2 * Real.pi * r)) := by
  have h := (bohr_circular_orbits (m := 2) (hbar := 3) (k := 5)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 (2 : ℕ+) r v hc
  convert h using 3 <;> norm_num <;> ring

example :
    (4 : ℝ) * 3 ^ 2 / (2 * (2 * 3 ^ 2 / (4 * Real.pi * 5))) =
      4 * (4 * Real.pi * 5 * 3 ^ 2 / (2 * 3 ^ 2)) / 2 ∧
    (2 * 3 ^ 2 / (4 * Real.pi * 5)) / (2 * 3) =
      2 * (3 ^ 2 / (4 * Real.pi * 5 * 3 * 7)) * 7 / 2 := by
  have hk : 0 < (2 * 3 ^ 2 / (4 * Real.pi * 5) : ℝ) := by positivity
  convert (bohr_circular_orbits (m := 2) (hbar := 3)
    (k := 2 * 3 ^ 2 / (4 * Real.pi * 5)) (by norm_num) (by norm_num) hk).2.2.2.1
      2 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (2 : ℕ+) using 1 <;>
        norm_num

example (H : QuantumMechanics.HydrogenAtom 3) (hk : 0 < H.k) :
    H.m * (H.k / (2 * (Constants.ℏ : ℝ))) ^ 2 / 2 +
      -H.k / (4 * (Constants.ℏ : ℝ) ^ 2 / (H.m * H.k)) = H.energyLevel 1 ∧
    H.energyLevel 1 = -(H.m * H.k ^ 2) / (8 * (Constants.ℏ : ℝ) ^ 2) := by
  have h := (bohr_circular_orbits H.m_pos Constants.ℏ_pos hk).2.2.2.2 H rfl rfl rfl 1
  norm_num [hydrogenEnergy] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  field_simp [Constants.ℏ_ne_zero]
  ring

end PhyslibExtTest.Chemistry.BohrCircularOrbits
