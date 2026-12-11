/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FermatThreeFourSevenGoodPrimeTraceTable

open MetaMathlibExt WeierstrassCurve.Affine

example [Fact (Nat.Prime 43)] :
    frobeniusTrace (⟨0, -147, 0, 5488, 0⟩ : WeierstrassCurve.Affine (ZMod 43)) = -12 := by
  exact congrArg (fun z : ℤ × ℤ × ℤ ↦ z.2.2)
    (fermat_three_four_seven_good_prime_trace_table 43 8 0 (-12) (by decide))
