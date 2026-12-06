/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA113250
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Tests for OEIS A113250

The tests cover noninitial odd indices in each residue class modulo six and
nonnegativity of every odd-indexed term.

Source: OEIS A113250, https://oeis.org/A113250; Formal Conjectures OEIS/113250.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/113250.lean;
KitaKen1/oeis-a113249-family-square-terms-lean, OeisA113249FamilyFC.lean, theorem
oeis_a113250_conjecture_solved (commit 9b999db),
https://github.com/KitaKen1/oeis-a113249-family-square-terms-lean/blob/9b999db08344184285e8050c2722c845fd5f5309/lean/OeisA113249FamilyFC.lean.
Moved from `OpenConjectures/NumberTheory/OeisA113250`.
-/

namespace MathlibExtTest.NumberTheory.OeisA113250

open MathlibExt.NumberTheory.OeisA113250Wanted

example : IsSquare (a 7) := conjecture_holds 3

example : IsSquare (a 9) := conjecture_holds 4

example : IsSquare (a 11) := conjecture_holds 5

example (n : ℕ) : 0 ≤ a (2 * n + 1) := (conjecture_holds n).nonneg

end MathlibExtTest.NumberTheory.OeisA113250
