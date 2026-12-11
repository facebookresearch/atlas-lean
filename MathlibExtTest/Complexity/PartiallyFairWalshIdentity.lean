/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PartiallyFairWalshIdentity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (S : Finset (Fin n)) :
    (∑ x : BoolCube n, (∏ i, if x i then p i else 1 - p i) * cubeChi n S x *
      ∏ i ∈ S, (cubeVal (x i) - (2 * p i - 1)) / (2 * Real.sqrt (p i * (1-p i)))) =
      ∏ i ∈ S, 2 * Real.sqrt (p i * (1 - p i)) := by
  have h := (partially_fair_walsh_identity p hp S (cubeChi n S)).2.2
    (fun x => by rw [sq, cubeChi_mul_self])
  simpa using h
