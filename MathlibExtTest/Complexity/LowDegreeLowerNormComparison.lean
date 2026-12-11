/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowDegreeLowerNormComparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real StatMech.Probability

example {n : ℕ} (f : BoolCube n → ℝ) (deg : ∀ S : Finset (Fin n), 0<S.card →
    boolFourierCoeff n f S=0) : bnt_qnorm 2 f ≤ bnt_qnorm (3/2) f := by
  simpa using (low_degree_lower_norm_comparison f 0 deg (3/2) (by norm_num) (by norm_num)).1
