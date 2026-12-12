/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshEllipsoidBiasFilter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (B : Finset (Finset (Fin n))) (w v : B → ℝ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (r : ℝ) (hr : 0 < r) :
    let H := fun i j : B => if i=j then 1/r^i.val.card else 0
    ∀ c : B → ℝ, (∑ i, (c i/w i)^2) ≤ 1 →
      (∑ i, ((∑ j, H i j*(r^j.val.card*c j))-c i)^2) = 0 := by
  intro H c hc
  have h := (walsh_ellipsoid_bias_filter B w v hw hv r hr 0 le_rfl).1 c hc
  apply le_antisymm _ (sum_nonneg fun _ _ => sq_nonneg _)
  simpa [H] using h
