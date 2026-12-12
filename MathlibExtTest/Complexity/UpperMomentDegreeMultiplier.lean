/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UpperMomentDegreeMultiplier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real StatMech.Probability

example {n : ℕ} (f : BoolCube n → ℝ) (w : Finset (Fin n) → ℝ) (hw : ∀ S, |w S| ≤ 1) :
    bnt_qnorm 5 (fun x => ∑ S : Finset (Fin n) with S.card≤2,
      w S*boolFourierCoeff n f S*cubeChi n S x) ≤
      4*bnt_qnorm 2 f := by
  have e := (upper_moment_degree_multiplier f 2 5 (by norm_num)).1 w (fun S _ => hw S)
  norm_num [sq_sqrt] at e ⊢; exact e
