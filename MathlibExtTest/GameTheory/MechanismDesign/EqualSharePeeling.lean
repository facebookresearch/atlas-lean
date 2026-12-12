/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.EqualSharePeeling
import Mathlib.Tactic

open MathlibExt.GameTheory.EqualSharePeeling Finset

example : step 6 (fun i : Fin 2 => if i = 0 then 3 else 2) univ = {0} := by
  ext i; fin_cases i <;> norm_num [step]
example : step 6 (fun i : Fin 2 => if i = 0 then 3 else 2) {0} = ∅ := by
  ext i; fin_cases i <;> norm_num [step]
example : (step 1 (fun i : ℕ => 1 / ((i : ℝ) + 2)))^[3] (range 5) = range 2 := by
  simpa using slow_profile 5 3
