/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StoppedHighPowerCorrection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let mass := fun (x : ℝ) (j : ℕ) => (1-x)^2*((j+1).choose 1:ℝ)*x^j
    ¬∃ f : ℕ → ℝ,(∀ j,0≤f j) ∧
      ∀ x∈Set.Ioo (0:ℝ) 1,HasSum (fun j => mass x j*f j) ((1-x)^3) := by
  intro mass; exact (stopped_high_power_correction 1 1 (by decide)).2.2.2.2

example (x : ℝ) : (1-x)^2 + (-1/2)*(2*(1-x)^2*x) = (1-x)^3 := by ring
