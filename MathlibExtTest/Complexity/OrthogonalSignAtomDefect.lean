/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OrthogonalSignAtomDefect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset

namespace MathlibExtTest.OrthogonalSignAtomDefect

/-! Four sign rows `(+,+)`, `(-,-)`, `(+,-)`, `(+,-)` with masses `1/4, 1/4, 1/2, 0`. The two
columns are orthonormal for these masses. Row `0` falls short of `1/2` by `1/4`, all of it from
row `1` (inner product `-2`); row `2` attains `1/2` although the massless row `3` has inner
product `2` with it. -/

private noncomputable def p : Fin 4 → ℝ := ![1/4, 1/4, 1/2, 0]

private def v : Fin 4 → Fin 2 → ℝ := ![![1, 1], ![-1, -1], ![1, -1], ![1, -1]]

private theorem hp : ∀ x, 0 ≤ p x := by
  intro x; fin_cases x <;> norm_num [p]

private theorem sgn : ∀ x i, v x i ^ 2 = 1 := by
  intro x i; fin_cases x <;> fin_cases i <;> norm_num [v]

private theorem orth : ∀ i j, (∑ x, p x * (v x i * v x j)) = if i = j then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four, p, v]

/-- The exact remainder for row `0`: the shortfall `1/4` equals the sum over the other rows. -/
example : (1 : ℝ) / 2 - p 0 = 1 / 4 ∧
    ∑ x ∈ univ.erase (0 : Fin 4),
      p x * ((∑ i, v 0 i * v x i) / (Fintype.card (Fin 2) : ℝ)) ^ 2 = 1 / 4 := by
  have h := (orthogonal_sign_atom_defect p v hp sgn orth 0).1
  simp only [Fintype.card_fin] at h
  refine ⟨by norm_num [p], ?_⟩
  simp only [Fintype.card_fin]
  rw [← h]; norm_num [p]

/-- The atom bound for row `0`. -/
example : p 0 ≤ 1 / 2 := by
  simpa using (orthogonal_sign_atom_defect p v hp sgn orth 0).2.1

/-- Row `0` misses the bound: row `1` has positive mass and inner product `-2` with it. -/
example : p 0 ≠ 1 / 2 := by
  intro h
  have := (orthogonal_sign_atom_defect p v hp sgn orth 0).2.2.mp (by simpa using h) 1
    (by decide) (by norm_num [p])
  norm_num [Fin.sum_univ_two, v] at this

/-- Row `2` attains the bound: every other row of positive mass is orthogonal to it, while the
massless row `3` is not. -/
example : p 2 = 1 / 2 := by
  have := (orthogonal_sign_atom_defect p v hp sgn orth 2).2.2.mpr (by
    intro x hx hpos
    revert hx hpos; fin_cases x <;> norm_num [Fin.sum_univ_two, p, v])
  simpa using this

example : ∑ i, v 2 i * v 3 i = 2 := by
  norm_num [Fin.sum_univ_two, v]

end MathlibExtTest.OrthogonalSignAtomDefect
