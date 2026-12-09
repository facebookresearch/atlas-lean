/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/113250.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c): the definition of `a` and the statement of `conjecture`.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# OEIS A113250

The recurrence `a` has square values at every odd index, as stated by `conjecture`
and proved by `conjecture_holds`. The proof uses `a (n + 6) = 4096 * a n`.

Source: OEIS A113250, https://oeis.org/A113250.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA113250Wanted

/-- The recurrence with initial values `-1, 4, 32, 64`. -/
def a : ℕ → ℤ
| 0 => -1
| 1 => 4
| 2 => 32
| 3 => 64
| n + 4 => -4 * a (n + 3) + 64 * a (n + 1) + 256 * a n

/-- Odd-indexed terms are perfect squares. -/
def conjecture : Prop :=
  ∀ n : ℕ, IsSquare (a (2 * n + 1))

private theorem a_add_six (n : ℕ) : a (n + 6) = 4096 * a n := by
  have h4 := a.eq_5 n
  have h5 := a.eq_5 (n + 1)
  have h6 := a.eq_5 (n + 2)
  simp only [Nat.add_assoc] at h5 h6
  rw [h6, h5, h4]
  ring

/-- **Odd-index terms of the OEIS A113250 recurrence are squares.** Let
$a : \mathbb{N} \to \mathbb{Z}$ be given by $a(0) = -1$, $a(1) = 4$, $a(2) = 32$, $a(3) = 64$ and
$a(n + 4) = -4\,a(n + 3) + 64\,a(n + 1) + 256\,a(n)$. Then $a(2n + 1)$ is the square of an integer
for every $n \ge 0$. This was conjectured in a comment on OEIS A113250, in the entry's original
version by Creighton Dement, Nov 18 2005, for every sequence of the family to which `a` belongs (`a`
is the case $m = 4$).

Source: OEIS A113250, https://oeis.org/A113250.

Source: Formal Conjectures, `FormalConjectures/OEIS/113250.lean` (commit 62f56e8e),
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/113250.lean. -/
public theorem conjecture_holds : conjecture := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · exact ⟨2, by norm_num [a]⟩
    · exact ⟨8, by norm_num [a]⟩
    · exact ⟨64, by norm_num [a]⟩
    · rw [show 2 * (n + 1 + 1 + 1) + 1 = (2 * n + 1) + 6 by omega, a_add_six]
      obtain ⟨y, hy⟩ := ih n (by omega)
      refine ⟨64 * y, ?_⟩
      rw [hy]
      ring

end MathlibExt.NumberTheory.OeisA113250Wanted
