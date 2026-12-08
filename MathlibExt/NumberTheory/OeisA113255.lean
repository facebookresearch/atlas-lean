/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The private helpers `b`, `a_step_six`, `b_square_step` and `a_odd_eq_square`
are adapted from `lean/OeisA113249FamilyFC.lean` in
KitaKen1/oeis-a113249-family-square-terms-lean at revision
9b999db08344184285e8050c2722c845fd5f5309.
Author: KitaKen1, as recorded in that commit's metadata.
Copyright holder: not specified in the source file or repository license.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The definitions `a` and `conjecture` originate in
`FormalConjectures/OEIS/113255.lean` in google-deepmind/formal-conjectures,
as cited below at revision main.
Copyright 2026 The Formal Conjectures Authors.
Authors: The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# OEIS A113255

The sequence `a` has square odd-indexed terms. The proof follows the recorded
identity `a (2m+1) = b_m^2`, where `b_0 = 2`, `b_1 = 73` and
`b_{m+2} = -4 b_{m+1} - 81 b_m`, by comparing the third-order recurrences
of the odd subsequence and the squares of this second-order integer sequence.

Source record `FC-OeisA113255`, ported from FormalConjectures
`OEIS/113255.lean` and checked against oeis.org/A113255. Fourth-order
recurrence (`m = 9` family member); odd-indexed terms are perfect squares.

References:
* OEIS A113255 (C. Dement, 2005), https://oeis.org/A113255.
* Public Lean proof, theorem `oeis_a113255_conjecture_solved`:
  https://github.com/KitaKen1/oeis-a113249-family-square-terms-lean/blob/9b999db08344184285e8050c2722c845fd5f5309/lean/OeisA113249FamilyFC.lean#L126-L134
* formal-conjectures `OEIS/113255.lean`:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/113255.lean
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA113255Wanted

/-- The recurrence with initial values `-1, 4, 227, 5329`. -/
def a : ℕ → ℤ
| 0 => -1
| 1 => 4
| 2 => 227
| 3 => 5329
| n + 4 => -4 * a (n + 3) + 324 * a (n + 1) + 6561 * a n

/-- Odd-indexed terms are perfect squares. -/
def conjecture : Prop :=
  ∀ n : ℕ, IsSquare (a (2 * n + 1))

private def b : ℕ → ℤ
| 0 => 2
| 1 => 73
| n + 2 => -4 * b (n + 1) - 81 * b n

private theorem a_step (n : ℕ) :
    a (n + 4) = -4 * a (n + 3) + 324 * a (n + 1) + 6561 * a n := by
  rfl

private theorem a_step_six (n : ℕ) :
    a (n + 6) = -65 * a (n + 4) + 5265 * a (n + 2) + 531441 * a n := by
  have h₀ := a_step n
  have h₁ := a_step (n + 1)
  have h₂ := a_step (n + 2)
  simp only [Nat.add_assoc] at h₁ h₂
  linear_combination h₂ - 4 * h₁ + 81 * h₀

private theorem b_square_step (n : ℕ) :
    b (n + 3) ^ 2 = -65 * b (n + 2) ^ 2 + 5265 * b (n + 1) ^ 2 +
      531441 * b n ^ 2 := by
  have h₀ : b (n + 2) = -4 * b (n + 1) - 81 * b n := by rfl
  have h₁ : b (n + 3) = -4 * b (n + 2) - 81 * b (n + 1) := by rfl
  rw [h₁, h₀]
  ring

private theorem a_odd_eq_square (n : ℕ) : a (2 * n + 1) = b n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · norm_num [a, b]
    · norm_num [a, b]
    · norm_num [a, b]
    · have h₀ := ih n (by omega)
      have h₁ := ih (n + 1) (by omega)
      have h₂ := ih (n + 2) (by omega)
      change a (2 * (n + 3) + 1) = b (n + 3) ^ 2
      rw [show 2 * (n + 3) + 1 = (2 * n + 1) + 6 by omega, a_step_six,
        show 2 * n + 1 + 4 = 2 * (n + 2) + 1 by omega,
        show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, h₀, h₁, h₂]
      exact (b_square_step n).symm

/-- **Conjecture holds.** -/
public theorem conjecture_holds : conjecture := by
  intro n
  rw [a_odd_eq_square]
  exact IsSquare.sq (b n)

end MathlibExt.NumberTheory.OeisA113255Wanted
