/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.GIFGaussianTransitions

/-! # Tests for independent Gaussian endpoint thresholding -/

@[expose] public section

open Neuroscience.GIF
open scoped NNReal

-- A mixed pattern selects an upper tail for one neuron and a lower tail for the other.
example (a b : ℝ) : patternMass (ι := Bool) (fun i ↦ if i then a else b) id =
    spikeTail a * (1 - spikeTail b) := by
  unfold patternMass
  rw [Fintype.prod_bool]
  simp

-- The empty pattern on a population of zero neurons has all the mass.
example (x : Fin 0 → ℝ) (b : Fin 0 → Bool) : patternMass x b = 1 := by simp [patternMass]

-- Even a never-reset neuron and one that was just reset have the same endpoint probability here.
example (θ : ℝ) (b : Unit → Bool) :
    patternMass (fun _ ↦ θ / Real.sqrt (leakResetVariance none)) b =
      patternMass (fun _ ↦ θ / Real.sqrt (leakResetVariance (some 0))) b := by
  rw [leakResetVariance_eq_one none, leakResetVariance_eq_one (some 0)]
