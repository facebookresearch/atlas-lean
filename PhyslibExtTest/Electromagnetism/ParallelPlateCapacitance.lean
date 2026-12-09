/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.ParallelPlateCapacitance

/-!
# Tests for the field of charged sheets and the parallel-plate capacitance

Nonzero charge densities test both sides of a single sheet and the three regions determined
by two plates. Positive separation, area, and permittivity give nonzero potential and charge.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 5-6, Eqs. (5.3)–(5.6), and Section 6-10, Eqs. (6.33)–(6.34).
-/

open Filter Topology MeasureTheory Real

namespace MathlibExtTest.Physics.ParallelPlateCapacitance

private noncomputable def disk (c σ ε R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 / (4 * π * ε)) • ∫ s in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * π),
    s • σ • (‖x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]‖ ^ 3)⁻¹ •
      (x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c])

example : Tendsto (fun R => disk 1 6 2 R !₂[3, 4, 5]) atTop
    (𝓝 ((3 / 2 : ℝ) • EuclideanSpace.single 2 1)) := by
  have h := (MathlibExt.Physics.parallelPlate_capacitance (σ := 6) (ε₀ := 2)
    (by norm_num)).1 1 !₂[3, 4, 5] (by norm_num)
  convert h using 1 <;> norm_num [disk]

example : Tendsto (fun R => disk 1 6 2 R !₂[3, 4, -3]) atTop
    (𝓝 ((-3 / 2 : ℝ) • EuclideanSpace.single 2 1)) := by
  have h := (MathlibExt.Physics.parallelPlate_capacitance (σ := 6) (ε₀ := 2)
    (by norm_num)).1 1 !₂[3, 4, -3] (by norm_num)
  convert h using 1 <;> norm_num [disk]

example : Tendsto (fun R => disk 1 (-6) 2 R !₂[3, 4, -3]) atTop
    (𝓝 ((3 / 2 : ℝ) • EuclideanSpace.single 2 1)) := by
  have h := (MathlibExt.Physics.parallelPlate_capacitance (σ := -6) (ε₀ := 2)
    (by norm_num)).1 1 !₂[3, 4, -3] (by norm_num)
  convert h using 1 <;> norm_num [disk]

example : Tendsto (fun R => disk 0 6 2 R !₂[3, 4, -2] - disk 4 6 2 R !₂[3, 4, -2])
    atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := by
  have h := (MathlibExt.Physics.parallelPlate_capacitance (σ := 6) (ε₀ := 2)
    (by norm_num)).2.1 4 !₂[3, 4, -2] (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [disk]

example : Tendsto (fun R => disk 0 6 2 R !₂[3, 4, 2] - disk 4 6 2 R !₂[3, 4, 2])
    atTop (𝓝 ((3 : ℝ) • EuclideanSpace.single 2 1)) := by
  have h := (MathlibExt.Physics.parallelPlate_capacitance (σ := 6) (ε₀ := 2)
    (by norm_num)).2.1 4 !₂[3, 4, 2] (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [disk]

example : Tendsto (fun R => disk 0 6 2 R !₂[3, 4, 7] - disk 4 6 2 R !₂[3, 4, 7])
    atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := by
  have h := (MathlibExt.Physics.parallelPlate_capacitance (σ := 6) (ε₀ := 2)
    (by norm_num)).2.1 4 !₂[3, 4, 7] (by norm_num) (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num [disk]

example : (∫ _t in (0 : ℝ)..4, (6 : ℝ) / 2) = 12 ∧
    (6 : ℝ) * 5 = (2 * 5 / 4) * 12 := by
  convert (MathlibExt.Physics.parallelPlate_capacitance (σ := 6) (ε₀ := 2)
    (by norm_num)).2.2 4 5 (by norm_num) (by norm_num) using 1 <;> norm_num

end MathlibExtTest.Physics.ParallelPlateCapacitance
