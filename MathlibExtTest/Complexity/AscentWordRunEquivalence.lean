/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AscentWordRunEquivalence
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∀ w, ascentWordMass (![1/4,3/4] : Fin 2 → ℝ) w =
    ascentWordMass (![3/4,1/4] : Fin 2 → ℝ) w := by
  apply (ascent_word_run_equivalence _ _).mpr
  intro k hk
  have lt : k < 2 := by simpa using hk
  interval_cases k <;> norm_num [ascentWordMass,ascentSuffix,List.replicate_succ,Fin.sum_univ_succ]

example :
    let p : Fin 2 → ℝ := ![1/4,3/4]
    ascentWordMass p [true] = 3/16 ∧ ascentWordMass p [true,true] = 0 := by
  norm_num [ascentWordMass,ascentSuffix,Fin.sum_univ_succ]
