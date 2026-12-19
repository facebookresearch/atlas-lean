/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CoinPriorMomentKernel
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (T : Finset ℝ) (v : ℝ → ℝ)
    (pos : ∀ x ∈ T, 0 < v x) (mom : ∀ j ≤ 2, (∑ x ∈ T, v x * x ^ j) = u ^ j) : u ∈ T := by
  classical
  have cert := coin_prior_moment_kernel {u} (fun _ => 1) (by simp) (by simpa using hu) (by simp)
  have eq := cert.2.2.2.2 T v pos (by simpa using mom) u
  by_contra no
  simp [no] at eq
