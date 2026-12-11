/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.BifurcatingMalthusianGrowth

@[expose] public section

open MeasureTheory ProbabilityTheory BifurcatingPopulation Set
open scoped ENNReal

-- Sisters share their birth date, independently of their own lifetimes.
example {Ω : Type*} (T : List Bool → Ω → ℝ) (v : List Bool) :
    birthDate T (true :: v) = birthDate T (false :: v) := rfl

-- Only lifetimes on the ancestral path enter a granddaughter's birth date.
example {Ω : Type*} (T : List Bool → Ω → ℝ) (ω : Ω) :
    birthDate T [false, true] ω = T [] ω + T [true] ω := by simp [birthDate]

-- A deterministic root of lifetime two followed by a residual time three gives birth at five;
-- equality belongs to the birth event, while time four is too early.
example (P : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel P] :
    nextLineageLaw P (Kernel.const ℝ (Measure.dirac 3)) 2 (Iic 5) = 1 ∧
      nextLineageLaw P (Kernel.const ℝ (Measure.dirac 3)) 2 (Iic 4) = 0 := by
  constructor <;> rw [nextLineageLaw_Iic] <;> norm_num [Measure.dirac_apply' _ measurableSet_Iic]
