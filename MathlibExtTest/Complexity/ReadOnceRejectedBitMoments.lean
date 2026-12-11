/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReadOnceRejectedBitMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {k : ℕ} (m : Fin k → ℕ) (sz : ∀ i, 0 < m i) (z : (i : Fin k) → BoolCube (m i))
    (i : Fin k) (j : Fin (m i)) (accepts : z i j=true) :
    let p := fun i (u : BoolCube (m i)) => if u=z i then (0:ℝ) else 1/((2:ℝ)^m i-1)
    (∑ x : (i : Fin k) → BoolCube (m i),(∏ h,p h (x h))*cubeVal (x i j))<0 := by
  intro p; have mean := (read_once_rejected_bit_moments m sz z).2.1 i j
  rw [show (∑ x : (i : Fin k) → BoolCube (m i),(∏ h,p h (x h))*cubeVal (x i j))=_ from mean]
  rw [accepts,cubeVal_true]
  exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (sz i).ne'))
