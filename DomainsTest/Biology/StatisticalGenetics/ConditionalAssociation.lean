/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.ConditionalAssociation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Conditional association tests

Concrete posterior values, disease-1 invariance, strict disease-2 monotonicity,
threshold equivalences on both sides, and the specified rare-disease prior threshold.
-/

namespace DomainsTest.Biology.ConditionalAssociation

open WantedExt.Biology.ConditionalAssociationWanted

private noncomputable def uniformPrior : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

private theorem uniformPrior_pos : ∀ i, 0 < uniformPrior i := by
  intro i
  fin_cases i <;> norm_num [uniformPrior]

private theorem uniformPrior_sum : ∑ i, uniformPrior i = 1 := by
  norm_num [uniformPrior, Fin.sum_univ_succ]

example : conditionalPosterior uniformPrior ![1, 2, 3, 6] = 3 / 4 := by
  have h := conditionalPosterior_eq uniformPrior ![1, 2, 3, 6]
    uniformPrior_pos uniformPrior_sum (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  convert h.1 using 1; norm_num [uniformPrior]

example : conditionalPosterior uniformPrior ![1, 5, 3, 15] =
    conditionalPosterior uniformPrior ![1, 2, 3, 6] := by
  have h := conditionalPosterior_eq uniformPrior ![1, 2, 3, 6]
    uniformPrior_pos uniformPrior_sum (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  convert h.2.1 5 (by norm_num) using 1; norm_num

example : conditionalPosterior uniformPrior ![1, 2, 3, 6] <
    conditionalPosterior uniformPrior ![1, 2, 4, 8] := by
  have h := conditionalPosterior_eq uniformPrior ![1, 2, 3, 6]
    uniformPrior_pos uniformPrior_sum (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  convert h.2.2.1 (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (4 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num : (3 : ℝ) < 4) using 1 <;> norm_num

example : ((2 : ℝ) / 3 < conditionalPosterior uniformPrior ![1, 2, 3, 6] ↔
    (2 : ℝ) < 3) ∧
    ((4 : ℝ) / 5 < conditionalPosterior uniformPrior ![1, 2, 3, 6] ↔ (4 : ℝ) < 3) := by
  have h := conditionalPosterior_eq uniformPrior ![1, 2, 3, 6]
    uniformPrior_pos uniformPrior_sum (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  constructor
  · convert h.2.2.2.1 (2 / 3) (by norm_num) (by norm_num) using 1;
      norm_num [uniformPrior]
  · convert h.2.2.2.1 (4 / 5) (by norm_num) (by norm_num) using 1;
      norm_num [uniformPrior]

private noncomputable def rarePrior : Fin 4 → ℝ :=
  ![99979 / 100000, 1 / 10000, 1 / 10000, 1 / 100000]

private theorem rarePrior_pos : ∀ i, 0 < rarePrior i := by
  intro i
  fin_cases i <;> norm_num [rarePrior]

private theorem rarePrior_sum : ∑ i, rarePrior i = 1 := by
  norm_num [rarePrior, Fin.sum_univ_succ]

example : ((9 : ℝ) / 10 < conditionalPosterior rarePrior ![1, 5, 91, 455] ↔
    (90 : ℝ) < 91) ∧
    ((9 : ℝ) / 10 < conditionalPosterior rarePrior ![1, 5, 89, 445] ↔ (90 : ℝ) < 89) ∧
    ¬ (9 : ℝ) / 10 < conditionalPosterior rarePrior ![1, 5, 90, 450] := by
  have threshold (x : ℝ) (hx : 0 < x) :=
    (conditionalPosterior_eq rarePrior ![1, 5, x, 5 * x]
      rarePrior_pos rarePrior_sum (by norm_num) (by norm_num) (by simpa using hx)
      (by simp)).2.2.2.2 (by norm_num [rarePrior]) (by norm_num [rarePrior])
        (by norm_num [rarePrior])
  refine ⟨?_, ?_, ?_⟩
  · convert threshold 91 (by norm_num) using 1 <;> norm_num
  · convert threshold 89 (by norm_num) using 1 <;> norm_num
  · have h := threshold 90 (by norm_num)
    norm_num at h
    exact not_lt.mpr h

end DomainsTest.Biology.ConditionalAssociation
