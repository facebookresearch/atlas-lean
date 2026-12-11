/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.QuadraticJuliaSet

open MathlibExt.Dynamics.NowhereDenseJuliaSetPositiveAreaAMR52Problem0041Wanted

-- `0` is fixed by `z ↦ z ^ 2`, so its orbit is bounded and it lies in the filled Julia set.
example : (0 : ℂ) ∈ filledJuliaSet 0 :=
  ⟨0, fun k => by simp⟩

-- The Julia set is the frontier of the filled Julia set.
example (c : ℂ) : juliaSet c = frontier (filledJuliaSet c) := rfl
