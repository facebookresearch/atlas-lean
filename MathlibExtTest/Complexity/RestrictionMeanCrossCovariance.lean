/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RestrictionMeanCrossCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g : BoolCube n → ℝ) (A B : Finset (Fin n)) (h : Disjoint A B) :
    let P := fun (f : BoolCube n → ℝ) (R : Finset (Fin n)) (x : BoolCube n) =>
      𝔼 y : BoolCube n,f (fun i => if i∈R then x i else y i)
    (𝔼 x,P f A x*P g B x)=(𝔼 x,P f A x)*(𝔼 x,P g B x) := by
  exact sub_eq_zero.mp ((restriction_mean_cross_covariance f g A B).2.2 h)
