/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA357513A357513SupercongruenceHolds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the OEIS A357513 supercongruence

The primes `3`, `5`, and `11` exercise the small-prime computations and the general
case. Direct computations at `2` and `7` show that both exclusions are necessary.

Statement reference: O. Kutal, A357513_conjecture, Proof.lean at
59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
-/

public section

namespace MathlibExtTest.NumberTheory.OeisA357513A357513SupercongruenceHolds

open MathlibExt.NumberTheory.OeisA357513Wanted

example : (a 2 : ℤ) ≡ 0 [ZMOD (3 : ℤ) ^ 4] := by
  exact a357513_supercongruence_holds 3 (by norm_num) (by decide) (by decide)

example : (a 4 : ℤ) ≡ 0 [ZMOD (5 : ℤ) ^ 4] := by
  exact a357513_supercongruence_holds 5 (by norm_num) (by decide) (by decide)

example : (a 10 : ℤ) ≡ 0 [ZMOD (11 : ℤ) ^ 4] := by
  exact a357513_supercongruence_holds 11 (by norm_num) (by decide) (by decide)

example : ¬ (a 1 : ℤ) ≡ 0 [ZMOD (2 : ℤ) ^ 4] := by
  norm_num [a, Finset.sum_Icc_succ_top, Nat.choose, Int.ModEq]

example : ¬ (a 6 : ℤ) ≡ 0 [ZMOD (7 : ℤ) ^ 4] := by
  have hnum : ((697621869 : ℚ) / 2000).num = 697621869 :=
    Rat.num_div_eq_of_coprime (a := 697621869) (b := 2000) (by decide) (by decide)
  norm_num [a, Finset.sum_Icc_succ_top, Nat.choose, Int.ModEq, hnum]

end MathlibExtTest.NumberTheory.OeisA357513A357513SupercongruenceHolds
