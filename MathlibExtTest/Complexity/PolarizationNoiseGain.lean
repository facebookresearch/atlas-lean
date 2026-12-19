/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolarizationNoiseGain
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : Bool → BoolCube n → ℝ) (h : ∀ x, f false x ≤ f true x) :=
  (polarization_noise_gain (1/2) (by constructor <;> norm_num) f).2.2.mpr
    (Or.inl (fun x => sub_nonneg.mpr (h x)))

-- The split form agrees with `boolNoiseStab`: the dictator on the distinguished bit has
-- stability `r`, computed through `splitNoiseStab`.
example (r : ℝ) : boolNoiseStab r (fun z : BoolCube 1 => cubeVal (z 0)) = r := by
  have h := splitNoiseStab_eq_boolNoiseStab r (fun b (_ : BoolCube 0) => cubeVal b)
  rw [← h]
  simp [splitNoiseStab, splitNoiseKernel]
  ring
