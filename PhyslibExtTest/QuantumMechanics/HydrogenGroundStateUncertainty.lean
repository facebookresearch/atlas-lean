/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumMechanics.HydrogenGroundStateUncertainty
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tests for the uncertainty estimate of the hydrogen ground state

At `ℏ = m = κ = 1` the Bohr radius is `1` and the trial energy is
`E a = 1 / (2 * a ^ 2) - 1 / a`: it is strictly decreasing on `(0, 1]`,
strictly increasing on `[1, ∞)` and minimal at `1` with value `-1 / 2`.
It is arbitrarily large near `0⁺` and eventually in `(-1, 0)` at infinity.

Source: N. Walet, *Quantum Mechanics*, Section 12.1, "The Uncertainty Principle",
[LibreTexts edition](https://phys.libretexts.org/Bookshelves/Quantum_Mechanics/Quantum_Mechanics_%28Walet%29/12%3A_Quantum_Mechanics_of_the_Hydrogen_Atom/12.01%3A_The_Uncertainty_Principle).
Further reading: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, Chapter 38, [online edition](https://www.feynmanlectures.caltech.edu/I_38.html).
-/

open Set Filter Topology

namespace MathlibExtTest.Physics.HydrogenGroundStateUncertainty

example : (0:ℝ) < (1:ℝ) ^ 2 / (1 * 1) :=
  (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).1

example : (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) 1 = -1 / 2 := by
  have hval := (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2.2.2.1
  have ha₀ : (1:ℝ) ^ 2 / (1 * 1) = 1 := by norm_num
  have hval2 : -(1 * (1:ℝ) ^ 2) / (2 * (1:ℝ) ^ 2) = -1 / 2 := by norm_num
  rw [ha₀, hval2] at hval
  exact hval

example : (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) 1
    < (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) (1 / 2) := by
  have hanti := (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.1
  have ha₀ : (1:ℝ) ^ 2 / (1 * 1) = 1 := by norm_num
  rw [ha₀] at hanti
  refine hanti (a := 1 / 2) (b := 1) ?_ ?_ ?_
  · rw [mem_Ioc]
    constructor <;> norm_num
  · rw [mem_Ioc]
    constructor <;> norm_num
  · norm_num

example : (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) 1
    < (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) 2 := by
  have hmono := (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2.1
  have ha₀ : (1:ℝ) ^ 2 / (1 * 1) = 1 := by norm_num
  rw [ha₀] at hmono
  refine hmono (a := 1) (b := 2) ?_ ?_ ?_
  · exact mem_Ici.mpr le_rfl
  · exact mem_Ici.mpr (by norm_num : (1:ℝ) ≤ 2)
  · norm_num

example : (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) 1
    ≤ (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) 3 := by
  have hmin := (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2.2.1
  have ha₀ : (1:ℝ) ^ 2 / (1 * 1) = 1 := by norm_num
  rw [ha₀] at hmin
  rw [isMinOn_iff] at hmin
  have h3 : (3:ℝ) ∈ Ioi 0 := mem_Ioi.mpr (by norm_num)
  exact hmin 3 h3

example : ∀ᶠ a : ℝ in 𝓝[>] 0, (100:ℝ) < (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a := by
  have hlim := (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2.2.2.2.1
  exact hlim.eventually (eventually_gt_atTop (100 : ℝ))

example : ∀ᶠ a : ℝ in atTop, (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) a
    ∈ Ioo (-1) 0 := by
  have hlim := (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2.2.2.2.2
  have hmem : ∀ᶠ y : ℝ in 𝓝[<] 0, y ∈ Ioo (-1) 0 :=
    eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0)) fun y hy => hy
  exact hlim.eventually hmem

example : Tendsto (fun a : ℝ => (1:ℝ) ^ 2 / (2 * 1 * a ^ 2) - 1 / a) atTop (𝓝 0) :=
  (MathlibExt.Physics.hydrogen_ground_state_uncertainty_estimate
    (ℏ := 1) (m := 1) (κ := 1) zero_lt_one zero_lt_one zero_lt_one).2.2.2.2.2.2.mono_right
    nhdsWithin_le_nhds

end MathlibExtTest.Physics.HydrogenGroundStateUncertainty
