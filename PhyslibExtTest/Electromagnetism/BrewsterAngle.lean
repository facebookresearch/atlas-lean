/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.BrewsterAngle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for `PhyslibExt.Electromagnetism.BrewsterAngle`

At normal incidence from index `1` into index `2`, the perpendicular reflectance equals the
square of the normal-incidence coefficient, and the perpendicular coefficient is nonzero.
-/

namespace PhyslibExtTest.Electromagnetism.BrewsterAngle

open PhyslibExt.Electromagnetism.ElectrostaticsAndLinearWaves WantedExt.Physics

example : ((1 * Real.cos 0 - 2 * Real.cos 0) / (1 * Real.cos 0 + 2 * Real.cos 0)) ^ 2 =
    fresnelR 1 2 ^ 2 :=
  ((brewsterAngle_fresnelReflection one_pos two_pos (by norm_num) ⟨le_rfl, by positivity⟩
    ⟨le_rfl, by positivity⟩ (by simp [snell]) (by norm_num)).2.2.2 rfl).1

example : (1 * Real.cos 0 - 2 * Real.cos 0) / (1 * Real.cos 0 + 2 * Real.cos 0) ≠ 0 :=
  (brewsterAngle_fresnelReflection one_pos two_pos (by norm_num) ⟨le_rfl, by positivity⟩
    ⟨le_rfl, by positivity⟩ (by simp [snell]) (by norm_num)).1

#print axioms brewsterAngle_fresnelReflection

end PhyslibExtTest.Electromagnetism.BrewsterAngle
