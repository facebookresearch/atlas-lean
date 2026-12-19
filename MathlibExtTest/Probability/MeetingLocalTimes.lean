/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MeetingLocalTimes
import Mathlib.Tactic

/-! # Sharp and strict second-moment bounds for two binary walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.3.2.2, Lemma 4.33 p. 107 and §2.4.3, Lemma 2.55 p. 39
provide independent-product and spectral context. The two-sample meeting checks below are
computed here, as is the distinction between a directed lag and a trace of a square. -/

open Finset Matrix MathlibExt.Probability.MeetingLocalTimes

private abbrev X := Bool × Bool
private noncomputable def reset : Matrix Bool Bool ℝ := fun _ _ ↦ 1 / 2
private lemma ds : reset ∈ doublyStochastic ℝ Bool := by
  rw [mem_doublyStochastic_iff_sum]; norm_num [reset]

private lemma sum2 (F : (Fin 2 → X) → ℝ) : (∑ w, F w) = ∑ a, ∑ b, F ![a, b] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ X)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _; rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  apply sum_congr rfl; intro b _; congr 1; funext i; fin_cases i <;> rfl

private lemma visits_two (a b : X) : visits 1 ![a, b] =
    (if a.1 = a.2 then 1 else 0) + (if b.1 = b.2 then 1 else 0) :=
  Fin.sum_univ_two (fun i ↦ if (![a,b] i).1 = (![a,b] i).2 then (1 : ℝ) else 0)

example : (∑ w, mass (1 : Matrix Bool Bool ℝ) 1 w * (visits 1 w) ^ 2) = 2 ∧
    (∑ w, if 0 < visits 1 w then mass (1 : Matrix Bool Bool ℝ) 1 w else 0) = 1 / 2 := by
  constructor <;> rw [sum2] <;>
    norm_num [mass, visits_two, Matrix.one_apply, Fintype.sum_prod_type]

example : (∑ w, mass reset 1 w * (visits 1 w) ^ 2) = 3 / 2 ∧
    (∑ w, if 0 < visits 1 w then mass reset 1 w else 0) = 3 / 4 := by
  constructor <;> rw [sum2] <;>
    norm_num [mass, visits_two, reset, Fintype.sum_prod_type]

example : 2 / 3 ≤ ∑ w, if 0 < visits 1 w then mass reset 1 w else 0 := by
  have h := at_least_one reset ds 1
  norm_num [lag, reset, Finset.sum_range_succ] at h; exact h

private def cycle : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i + 1 = j then 1 else 0

-- A nonsymmetric permutation has positive joint meeting lag but its ordinary square has no loops.
example : lag cycle 1 = 1 / 3 ∧ (cycle ^ 2).trace = 0 := by
  norm_num [cycle, lag, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
