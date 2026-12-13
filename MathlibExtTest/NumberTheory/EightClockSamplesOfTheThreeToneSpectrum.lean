/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EightClockSamplesOfTheThreeToneSpectrum

import Mathlib

example : ∃ f : Fin 8 → ℝ, (∑ j, f j * f j) / 8 = 47 / 2 := by
  let f (j : Fin 8) :=
    let t := -2 + Real.pi * (j.val : ℝ) / 2
    5 * Real.cos (-t-2) + 2 * Real.cos (t/2+1) + 3 * Real.cos (2*t+4)
  exact ⟨f, MetaMathlibExt.eight_clock_samples_of_the_three_tone_spectrum.2.2.2.2.2.2.2.1⟩
