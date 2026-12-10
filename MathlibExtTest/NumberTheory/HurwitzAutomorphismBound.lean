/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.HurwitzAutomorphismBound

namespace MathlibExtTest.NumberTheory.HurwitzAutomorphismBound

open HurwitzAutomorphism

/-! The bound `41 / 42` is attained by `(2, 3, 7)`. -/

example : (1 / 2 + 1 / 3 + 1 / 7 : ℚ) = 41 / 42 := by norm_num

example : (1 / 2 + 1 / 3 + 1 / 7 : ℚ) ≤ 41 / 42 :=
  one_div_add_one_div_add_one_div_le (a := 2) (b := 3) (c := 7) (by norm_num)

/-- With a zero entry (where `1 / 0 = 0`) the bound still holds. -/
example : (1 / 0 + 1 / 2 + 1 / 3 : ℚ) ≤ 41 / 42 :=
  one_div_add_one_div_add_one_div_le (a := 0) (b := 2) (c := 3) (by norm_num)

/-! The bracket for branch orders `2, 3, 7` over a quotient of genus `0` is exactly `1 / 42`, so
the bound `1 / 42` is sharp. -/

example : (2 * (0 : ℕ) - 2 : ℚ) + ∑ i : Fin 3, (1 - 1 / ((![2, 3, 7] : Fin 3 → ℕ) i : ℚ)) =
    1 / 42 := by
  simp [Fin.sum_univ_three]
  norm_num

example : (1 / 42 : ℚ) ≤ (2 * (0 : ℕ) - 2 : ℚ) +
    ∑ i : Fin 3, (1 - 1 / ((![2, 3, 7] : Fin 3 → ℕ) i : ℚ)) :=
  one_div_forty_two_le (s := Finset.univ) (fun i _ ↦ by fin_cases i <;> simp)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- Klein's quartic: genus `3`, a group of order `168 = 84 (3 - 1)` with branch orders `2, 3, 7`
over a quotient of genus `0`; the bound `84 (g - 1)` is attained. -/
example : 168 ≤ 84 * (3 - 1) :=
  le_eighty_four_mul (s := Finset.univ) (m := ![2, 3, 7])
    (fun i _ ↦ by fin_cases i <;> simp) (n := 168) (g := 3) (h := 0) (by norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

/-- A sum of four terms `1 - 1 / m i` exceeding `2` exceeds it by at least `1 / 42`. -/
example (m : Fin 4 → ℕ) (hm : ∀ i ∈ Finset.univ, 2 ≤ m i)
    (h : 2 < ∑ i, (1 - 1 / (m i : ℚ))) : 2 + 1 / 42 ≤ ∑ i, (1 - 1 / (m i : ℚ)) :=
  two_add_one_div_forty_two_le_sum hm h

/-- For branch orders `2, 3, 8` over genus `0` the bracket is `1 / 24`, so the Riemann–Hurwitz
equation for a group of order `n` acting with these data on a surface of genus `g ≥ 2` gives
`n = 48 (g - 1)`, within the bound `84 (g - 1)`. -/
example {n g : ℕ} (hg : 2 ≤ g) (hRH : (2 * g - 2 : ℚ) = n * (1 / 24)) :
    n = 48 * (g - 1) ∧ n ≤ 84 * (g - 1) := by
  refine ⟨?_, le_eighty_four_mul (s := Finset.univ) (m := ![2, 3, 8])
    (fun i _ ↦ by fin_cases i <;> simp) (h := 0) hg
    (by rw [hRH]; simp [Fin.sum_univ_three]; norm_num)⟩
  have hn : (n : ℚ) = 48 * ((g - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ g)]
    push_cast
    linarith
  exact_mod_cast hn

end MathlibExtTest.NumberTheory.HurwitzAutomorphismBound
