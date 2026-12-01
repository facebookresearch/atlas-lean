/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientOfTotientComplement

open MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted

-- The first witness has totient 8, complement 22, and complement totient 10.
example : Nat.totient 30 = 8 ∧ 30 - Nat.totient 30 = 22 ∧
    Nat.totient (30 - Nat.totient 30) = 10 := by
  decide

-- The strict inequality holds at the first two distinct witnesses.
example : Nat.totient 30 < Nat.totient (30 - Nat.totient 30) ∧
    Nat.totient 60 < Nat.totient (60 - Nat.totient 60) := by
  decide

example : totientDeficitInfinitelyOften := totientDeficitInfinitelyOften_holds
