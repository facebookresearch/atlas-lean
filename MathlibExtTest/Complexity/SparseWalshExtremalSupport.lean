/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseWalshExtremalSupport
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (hn : f ≠ 0)
    (support : ((univ : Finset (BoolCube n)).filter fun x => f x ≠ 0).card *
      ((univ : Finset (Finset (Fin n))).filter fun S => boolFourierCoeff n f S ≠ 0).card = 2^n)
    (x : BoolCube n) (hx : f x ≠ 0) :
    f x ^ 2 = ((univ : Finset (Finset (Fin n))).filter fun S => boolFourierCoeff n f S ≠ 0).card *
      (𝔼 y, f y^2) := by
  have h := sparse_walsh_extremal_support f hn
  exact h.2.2.mp (h.2.1.mpr support) x (mem_filter.mpr ⟨mem_univ _,hx⟩)
