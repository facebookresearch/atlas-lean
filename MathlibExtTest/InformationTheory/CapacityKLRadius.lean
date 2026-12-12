/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CapacityKLRadius

open MeasureTheory ProbabilityTheory InformationTheory InformationTheory.KernelChannel
open scoped ENNReal

-- A single-symbol input channel has capacity zero and its actual row is the unique center.
example {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] (W : Kernel Unit Y)
    [IsMarkovKernel W] (hC : (⨆ P, mutualInfoNats W P) = 0) :
    ∃! R : ProbabilityMeasure Y, klDiv (W ()) R = 0 := by
  obtain ⟨h, _⟩ := capacity_eq_row_radius W (by rw [hC]; simp)
  simpa only [hC, iSup_unique] using h
