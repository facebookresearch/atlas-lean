/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.FiniteOccupancy
import Mathlib.Tactic.NormNum

/-! # Tests for the finite occupancy rates -/

open ProbabilityTheory.FiniteOccupancy

-- At the same interior index the three profiles give distinct values.
example : noise .rising 5 2 ⟨2, by decide⟩ = 20 := by norm_num [noise]
example : noise .falling 5 2 ⟨2, by decide⟩ = 30 := by norm_num [noise]
example : noise .quadratic 5 2 ⟨2, by decide⟩ = 12 := by norm_num [noise]

-- Both profiles that would be nonzero at one boundary are explicitly clamped there.
example : noise .rising 5 2 ⟨5, by decide⟩ = 0 := by norm_num [noise]
example : noise .falling 5 2 0 = 0 := by norm_num [noise]

-- A singleton state has no jumps in either direction.
example : birthRate 0 3 (noise .rising 0 2) 0 = 0 := by norm_num [birthRate, noise]
example : deathRate 0 5 (noise .falling 0 2) 0 = 0 := by norm_num [deathRate, noise]

-- At an interior index sharing the perturbation changes both rates but not their difference.
example : birthRate 5 3 (noise .quadratic 5 2) ⟨2, by decide⟩ = 21 := by
  norm_num [birthRate, noise]
example : deathRate 5 4 (noise .quadratic 5 2) ⟨2, by decide⟩ = 20 := by
  norm_num [deathRate, noise]
example : birthRate 5 3 (noise .quadratic 5 2) ⟨2, by decide⟩ -
    deathRate 5 4 (noise .quadratic 5 2) ⟨2, by decide⟩ = 1 := by
  rw [birthRate_sub_deathRate]
  norm_num

-- The same rates are the actual entries of a valid nearest-neighbor generator.
example : generator 5 3 4 (noise .quadratic 5 2) ⟨2, by decide⟩ ⟨3, by decide⟩ = 21 := by
  rw [generator_up 5 3 4 _ (by decide)]
  norm_num [birthRate, noise]

example : generator 5 3 4 (noise .quadratic 5 2) ⟨2, by decide⟩ ⟨1, by decide⟩ = 20 := by
  rw [generator_down 5 3 4 _ (by decide)]
  norm_num [deathRate, noise]

example : generator 5 3 4 (noise .rising 5 2) ⟨1, by decide⟩ ⟨3, by decide⟩ = 0 :=
  generator_eq_zero_of_nonadjacent 5 3 4 _ (by decide) (by decide) (by decide)

example : ProbabilityTheory.IsRateMatrix (generator 5 3 4 (noise .quadratic 5 2)) :=
  isRateMatrix_generator 5 (by norm_num) (by norm_num) (noise_nonneg .quadratic 5 (by norm_num))
