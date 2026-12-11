/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowerExponentDegreeProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real StatMech.Probability

example {n : ℕ} (f : BoolCube n → ℝ) :
    bnt_qnorm (5/4) (fun x => ∑ S : Finset (Fin n) with S.card≤2,
      boolFourierCoeff n f S*cubeChi n S x) ≤ 4*bnt_qnorm (5/4) f := by
  have h := (lower_exponent_degree_projection f 2 (5/4) (by norm_num) (by norm_num)).2
  norm_num [Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ))] at h ⊢; exact h
