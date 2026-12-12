/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EdgeParityBiasCalibration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} [NeZero n] (E : Fin n → Fin n → Prop) (conn : ∀ i j, Relation.EqvGen E i j)
    (m : Fin n → ℝ) (hm : ∀ i,m i∈Set.Ioo (0:ℝ) 1) (i : Fin n) (loop : E i i)
    (a : Fin n → ℝ) (ha : ∀ j,a j∈Set.Ioo (0:ℝ) 1)
    (eq : ∀ u v,E u v → a u*a v=m u*m v) : a=m := by
  apply (edge_parity_bias_calibration E conn m hm).2.mpr _ a ⟨ha,eq⟩
  rintro ⟨c,color⟩; exact color i i loop rfl
