/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubsetFirst
import Mathlib.Tactic

/-!
# Tests for the first element of a random subset

With two elements kept with probabilities `1/2` and `1/3`, the least element is `0` with
probability `1/2` and `1` with probability `1/3 · 1/2 = 1/6`, and the subset is empty with
probability `1/2 · 2/3 = 1/3`. The least element, counted as `2` for the empty subset, then has
mean `1/6 + 2/3 = 5/6`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory unitInterval Finset MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExtTest.Probability.Combinatorics.RandomSubsetFirst

/-- The indicator `(false, true, true)` has least element `1`. -/
example : firstElem ![false, true, true] = some 1 := by
  rw [firstElem_eq_some_iff]
  decide

/-- The indicator of the empty subset has no least element. -/
example : firstElem (fun _ : Fin 3 => false) = none :=
  firstElem_eq_none_iff.2 fun _ => rfl

-- Inclusion probabilities `1/2` and `1/3`.
private noncomputable def p : Fin 2 → I :=
  ![⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]

/-- The least element is `1` with probability `1/6`. -/
example : (randomSubsetLaw p).real {ω | firstElem ω = some 1} = 1 / 6 := by
  rw [(randomSubsetLaw_real_firstElem p).1]
  have h : Iio (1 : Fin 2) = {0} := by decide
  rw [h, prod_singleton]
  simp [p]
  norm_num

/-- The subset is empty with probability `1/3`. -/
example : (randomSubsetLaw p).real {ω | firstElem ω = none} = 1 / 3 := by
  rw [(randomSubsetLaw_real_firstElem p).2, Fin.prod_univ_two]
  simp [p]
  norm_num

/-- The least element, counted as `2` for the empty subset, has mean `5/6`. -/
example : ∫ ω, (firstElem ω).elim (2 : ℝ) (fun i => (i : ℝ)) ∂randomSubsetLaw p = 5 / 6 := by
  rw [integral_comp_firstElem p fun o => o.elim (2 : ℝ) fun i => (i : ℝ), Fin.sum_univ_two,
    Fin.prod_univ_two]
  have h0 : Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Iio (1 : Fin 2) = {0} := by decide
  rw [h0, h1, prod_empty, prod_singleton]
  simp [p]
  norm_num

end MathlibExtTest.Probability.Combinatorics.RandomSubsetFirst
