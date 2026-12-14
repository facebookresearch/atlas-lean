/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomMultisetSmallBias
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

open MeasureTheory Real

example (n m : ℕ) (h : 2 * (2*(n:ℝ)+1) * log 2 ≤ m * (1/2:ℝ)^2) :
    (Measure.pi (fun _ : Fin m => (PMF.uniformFintype (BoolCube n)).toMeasure)).real
      {s : Fin m → BoolCube n | ∃ S : Finset (Fin n), S.Nonempty ∧ 1/2 ≤ |𝔼 i, cubeChi n S (s i)|}
        ≤ 1/(2:ℝ)^n :=
  (random_multiset_is_small_bias n m (by norm_num : (0:ℝ) < 1/2)).2 h
