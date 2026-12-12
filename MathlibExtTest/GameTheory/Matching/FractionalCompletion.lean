/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.FractionalCompletion
import Mathlib.Tactic

open MathlibExt.GameTheory.FractionalCompletion

-- Missing row totals of 1 and 1/2 need not be distributed uniformly.
private noncomputable def a (i j : Fin 2) : ℝ := if i=1 ∧ j=1 then 1 / 2 else 0
example : complete a 0 1 = 1 / 3 := by norm_num [complete, a, Fin.sum_univ_two]
example : complete a 1 1 = 2 / 3 := by norm_num [complete, a, Fin.sum_univ_two]
