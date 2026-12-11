/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneWalshPivotalDeficit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (inc : Monotone f) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∈ S) (zero : boolFourierCoeff n f {i} = 0) :
    boolFourierCoeff n f S = 0 := by
  have h := ((monotone_walsh_pivotal_deficit f inc).1 S i hi).2.2.2.1
  change |boolFourierCoeff n f S| ≤ boolFourierCoeff n f {i} at h
  rw [zero] at h; exact abs_nonpos_iff.mp h
