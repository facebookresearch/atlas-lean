/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.AgeStructuredPatchThreshold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set AgeStructuredPatch

example (B : ℝ) (Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    nextGeneration B (fun _ _ => 0) Y = 0 := by
  ext i j; simp [nextGeneration]

example (B : ℝ) (m : ℝ → Fin 2 → ℝ) (i j : Fin 2) (hij : i ≠ j) :
    nextGeneration B m (fun _ => 1) i j = 0 := by
  simp [nextGeneration, Matrix.one_apply, hij]
