/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenCubePoincareRemainder
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (h : ∀ x, f (fun i => !(x i)) = f x)
    (sat : boolTotalInfluence f = 2 * boolVariance f) (S : Finset (Fin n)) (above : 2 < S.card) :
    boolFourierCoeff n f S = 0 :=
  (even_cube_poincare_remainder f h).2.2.mp (sub_eq_zero.mpr sat) S above
