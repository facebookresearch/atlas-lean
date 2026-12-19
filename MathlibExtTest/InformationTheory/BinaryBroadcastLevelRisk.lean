/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryBroadcastLevelRisk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open InformationTheory Finset

-- Critical correlation gives a linear, rather than bounded, normalized second moment.
example (r : ℝ) (hc : 2 * r^2 = 1) (K : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (h0 : ∀ x y, K 0 x y = 1)
    (hs : ∀ n x y, K (n + 1) x y = if x 0 = y 0 then K n (Fin.tail x) (Fin.tail y)
      else r^(2*(n+1))) (n : ℕ) :
    (∑ x, ∑ y, K n x y) / ((2*r)^(2*n)) = 1 + (n : ℝ)/2 := by
  have hr : r ≠ 0 := by intro z; simp [z] at hc
  have h := binary_broadcast_level_risk r hr K h0 hs n
  simpa [hc] using h
