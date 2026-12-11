/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HardMaskNoiseApproximation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∑ S : Finset (Fin n), ((∏ i ∈ S, r i)-(if S ⊆ ∅ then 1 else 0))^2) =
      (∏ i, (1+(r i)^2))-1 := by
  have h := (hard_mask_noise_approximation r hr).1 ∅
  simp at h ⊢; linarith only [h]
