/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.GeneralizedSingletonBound

/-!
# Tests for the generalized Singleton bound

The binary repetition code `{000, 111}` is list decodable from one error with list size one,
so `a = 2` and the size bound `|C| ≤ 1 * 2 ^ (3 - 2) = 2` is attained. The full binary space
of length two shows that the dimension clause needs `q > L`: with `L = 2`, `e = 1` and `a = 1`,
its dimension two exceeds `n - a = 1`.
-/

namespace MathlibExtTest.Combinatorics.Coding.GeneralizedSingletonBound

open InformationTheory MathlibExt.Combinatorics.Coding.ListDecoding

/-- The binary repetition code of length three. -/
private def repetition : Finset (Fin 3 → Bool) := {fun _ => false, fun _ => true}

private theorem repetition_card : repetition.card = 2 := by decide

private theorem repetition_isListDecodable : IsListDecodable repetition 1 1 := by
  unfold IsListDecodable
  decide

/-- The size bound is attained by the repetition code. -/
example : repetition.card ≤ 1 * 2 ^ (3 - 2) :=
  (generalizedSingletonBound repetition (by simp) le_rfl (by norm_num) (by norm_num)
    repetition_isListDecodable).1

example : repetition.card = 1 * 2 ^ (3 - 2) := by rw [repetition_card]; norm_num

/-- The full binary space of length two is list decodable from one error with list size `2`
only if no ball of radius one holds three words, which fails: the hypothesis `q > L` of the
dimension clause cannot be met here, and the dimension `2` would exceed `n - a = 1`. -/
example : ¬ IsListDecodable (Finset.univ : Finset (Fin 2 → Bool)) 1 2 := by
  unfold IsListDecodable
  decide

/-- With `L = 3`, the full binary space of length two is list decodable from one error, and
the size bound `4 ≤ 3 * 2 ^ (2 - 1)` holds. -/
example : (Finset.univ : Finset (Fin 2 → Bool)).card ≤ 3 * 2 ^ (2 - 1) := by
  refine (generalizedSingletonBound (e := 1) (a := 1) _ (by simp) (by norm_num) (by norm_num) (by norm_num)
    ?_).1
  unfold IsListDecodable
  decide

end MathlibExtTest.Combinatorics.Coding.GeneralizedSingletonBound
