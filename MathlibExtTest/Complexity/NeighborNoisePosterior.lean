/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NeighborNoisePosterior
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : BoolCube n → ℝ) (nn : ∀ x, 0 ≤ p x) (mass : ∑ x, p x = 1)
    (r : ℝ) (nz : r ≠ 0) (hr : |r| < 1) (y : BoolCube n) (i : Fin n) :
    let K := fun x z : BoolCube n => ∏ j, (1+r*cubeVal (x j)*cubeVal (z j))/2
    let m := fun z => ∑ x,p x*K x z
    0 < m y ∧ 0 < m (flipCoord y i) := by
  exact ⟨(neighbor_noise_posterior p nn mass r nz hr y i).1,
    (neighbor_noise_posterior p nn mass r nz hr (flipCoord y i) i).1⟩
