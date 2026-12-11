/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EquiangularLinesFixedAngle
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tests for equiangular lines with a fixed angle
-/

namespace MathlibExtTest.Combinatorics.EquiangularLinesFixedAngle

open Filter Topology
open MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle

/-- The empty set is an equiangular system for every angle and dimension. -/
private def emptySystem (α : ℝ) (d : ℕ) : EquiangularLines α d :=
  ⟨∅, by simp, by simp⟩

example (α : ℝ) (d : ℕ) : (emptySystem α d).carrier.ncard = 0 := by
  simp [emptySystem]

-- If the spectral radius order is infinite, then `N α d / d → 1`.
example (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hk : spectralRadiusOrder ((1 - α) / (2 * α)) = ⊤) :
    Tendsto (fun d : ℕ => (N α d : ℝ) / d) atTop (𝓝 1) := by
  obtain ⟨e, he, hN⟩ := (theorem_1_2 α hα).2 hk
  have he0 : Tendsto (fun d : ℕ => e d / d) atTop (𝓝 0) := he.tendsto_div_nhds_zero
  have h1 : Tendsto (fun d : ℕ => 1 + e d / d) atTop (𝓝 1) := by
    simpa using he0.const_add 1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [hN d]
  field_simp

end MathlibExtTest.Combinatorics.EquiangularLinesFixedAngle
