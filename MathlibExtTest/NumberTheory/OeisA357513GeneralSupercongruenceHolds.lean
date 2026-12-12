/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA357513GeneralSupercongruenceHolds
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the generalized OEIS A357513 supercongruence

The examples exercise each exceptional-prime predicate case and the prime two.

Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/

namespace MathlibExtTest.NumberTheory.OeisA357513GeneralSupercongruenceHolds

open MathlibExt.NumberTheory.OeisA357513Wanted

example : (u 1 (5 - 1) : ZMod (5 ^ 4)) = 0 :=
  (general_supercongruence_holds 1 5 (by norm_num)).mpr (by norm_num)

example : (u 1 (3 - 1) : ZMod (3 ^ 4)) = 0 :=
  (general_supercongruence_holds 1 3 (by norm_num)).mpr (by norm_num)

example : (u 1 (7 - 1) : ZMod (7 ^ 4)) ≠ 0 :=
  (general_supercongruence_holds 1 7 (by norm_num)).not.mpr (by norm_num)

example : (u 1 (2 - 1) : ZMod (2 ^ 4)) ≠ 0 :=
  (general_supercongruence_holds 1 2 (by norm_num)).not.mpr (by norm_num)

end MathlibExtTest.NumberTheory.OeisA357513GeneralSupercongruenceHolds
