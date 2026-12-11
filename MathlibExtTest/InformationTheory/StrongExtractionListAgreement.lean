/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StrongExtractionListAgreement
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open InformationTheory.StrongListAgreement Finset

-- Ternary correction: the true TV is 1/3, while the largest atom excess is 1/6.
-- Thus M−1=2 is attained; the factor M/2 in the printed intermediate inequality fails.
private noncomputable def p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
example : (∑ y, p y) = 1 ∧ (∀ y, p y - 1 / 3 ≤ 1 / 6) ∧
    (∑ y, |p y - 1 / 3|) / 2 = 1 / 3 ∧ (3 / 2 : ℝ) * (1 / 6) < 1 / 3 := by
  constructor
  · norm_num [p, Fin.sum_univ_succ]
  constructor
  · intro y; fin_cases y <;> norm_num [p]
  · norm_num [p, Fin.sum_univ_succ]

-- Every seed outputs its own bit. Ignoring the seed gives a fair marginal, but the joint
-- law is supported on the diagonal, so its strong error is 1/2; the identity word detects it.
private def echo (_ : Unit) (d : Bool) := d
example : (∀ y : Bool, (∑ d, mass echo (fun _ ↦ 1) d y) / 2 = 1 / 2) ∧
    distance echo (fun _ ↦ 1) = 1 / 2 ∧ agreement echo id () = 1 := by
  constructor
  · intro y; cases y <;> norm_num [mass, echo, Fintype.sum_bool]
  · rw [distance_eq]; norm_num [Fintype.sum_bool, mass, echo, agreement]

-- Two different labels describe the same word. Both are counted at strict agreement > 1/2;
-- neither is counted once the cutoff is exactly one.
private def duplicates (x : Fin 3) (d : Bool) := if x = 2 then !d else d
example : candidates duplicates 0 id = {0, 1} ∧ candidates duplicates (1 / 2) id = ∅ := by
  constructor <;> ext x <;> fin_cases x <;>
    norm_num [candidates, agreement, duplicates,
      show (univ : Finset Bool) = {true, false} by decide,
      filter_insert, filter_singleton]
