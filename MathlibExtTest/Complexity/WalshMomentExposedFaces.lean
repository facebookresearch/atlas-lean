/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshMomentExposedFaces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) (z : BoolCube n)
    (tie : (∑ S∈F,w S*cubeChi n S z)=0) :
    ¬ ∃! g : BoolCube n → ℝ, (∀ x, |g x| ≤ 1) ∧
      (∑ S∈F,w S*boolFourierCoeff n g S)=(𝔼 x, |∑ S∈F,w S*cubeChi n S x|) := by
  intro one; exact (walsh_moment_exposed_faces F w).2.2.mp one z tie
