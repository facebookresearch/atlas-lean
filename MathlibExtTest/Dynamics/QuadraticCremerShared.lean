/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.QuadraticCremerShared

open MathlibExt.Dynamics.CremerCriticalPointAccessibleAMR52Problem0030Wanted

-- `0` is a fixed point of every `P_α`.
example (α : ℝ) : quadMap α 0 = 0 := by
  simp [quadMap]

-- The multiplier at `α = 0` is `1`.
example : multiplier 0 = 1 := by
  simp [multiplier]

-- The fixed point `0` has a bounded orbit, so it lies in the filled Julia set.
example (α : ℝ) : (0 : ℂ) ∈ filledJuliaSet α :=
  ⟨0, fun k => by simp [Function.iterate_fixed (show quadMap α 0 = 0 by simp [quadMap])]⟩

-- A Cremer parameter is irrational.
example (α : ℝ) (h : IsCremer α) : Irrational α :=
  h.1
