/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.FellerAncestorSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Boundary and arithmetic checks for Feller ancestor sampling -/

open MathlibExt.Probability.FellerGenealogy
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.FellerGenealogy

-- The only family is selected with probability one even under the zero-mass convention.
example (mass : Fin 1 → ℝ≥0) : ancestorSamplingWeight (l := 0) mass 0 = 1 := by
  simpa only [Fin.sum_univ_one] using sum_ancestorSamplingWeight (l := 0) mass

-- Three repeated draws from one of two families still represent just one family.
example : sampledAncestorCount (l := 1) (fun _ : Fin 3 => (1 : Fin 2)) = 1 := by decide

-- Two draws and two families give counts one and two with probabilities 2/3 and 1/3.
example : fellerAncestorCountProbability 2 2 1 = 2 / 3 ∧
    fellerAncestorCountProbability 2 2 2 = 1 / 3 := by
  norm_num [fellerAncestorCountProbability, show Nat.ascFactorial 2 2 = 6 by decide,
    show Nat.choose 2 1 = 2 by decide, show Nat.choose 2 2 = 1 by decide,
    show Nat.choose 1 1 = 1 by decide]

end MathlibExtTest.Probability.FellerGenealogy
