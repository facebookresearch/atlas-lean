/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.TermArith
public meta import CSLibExt.Computability.Complexity.LogReg.TermArith

/-! Tests for the arithmetic terms.

The evaluator keeps loop accumulators as functions, so its running time grows exponentially with
the number of rounds; the tests use small arguments. -/

namespace Cslib.Complexity.LogReg.Tests

open Tm

#guard eval mulT [] ![6, 7] = 42
#guard eval divT [] ![7, 3] = 2
#guard eval modT [] ![7, 3] = 1
#guard eval divT [] ![5, 0] = 0
#guard eval modT [] ![5, 0] = 5
#guard eval powT [] ![3, 4] = 81
#guard eval clogT [] ![9] = 4
#guard eval clogT [] ![1] = 0
#guard eval eqT [] ![4, 4] = 1
#guard eval eqT [] ![4, 5] = 0
#guard eval notT [] ![0] = 1
#guard eval andT [] ![2, 0] = 0
#guard eval orT [] ![2, 0] = 1
#guard eval (table (· * 10) 5) [] ![3] = 30
#guard eval (table (· * 10) 5) [] ![7] = 0
#guard eval (app mulT ![len, read (const 1)]) [true, true, false] ![] = 3
#guard eval (mul len (const 5) : Tm 0) [true, false] ![] = 10
#guard eval (div (const 7) len : Tm 0) [true, false] ![] = 3
#guard eval (mod (const 7) len : Tm 0) [true, false] ![] = 1

example (x : List Bool) : Bounded 11 x (mul (const 2) (const 5) : Tm 0) ![] := by simp
example (x : List Bool) : ¬ Bounded 10 x (mul (const 2) (const 5) : Tm 0) ![] := by simp
example (x : List Bool) : Bounded 8 x (div (const 7) (const 2) : Tm 0) ![] :=
  bounded_div (by simp) (by simp) (by decide)
example (x : List Bool) : Bounded 8 x (mod (const 7) (const 2) : Tm 0) ![] :=
  bounded_mod (by simp) (by simp) (by decide)

end Cslib.Complexity.LogReg.Tests

#print axioms Cslib.Complexity.LogReg.Tm.eval_clogT
#print axioms Cslib.Complexity.LogReg.Tm.bounded_clogT
#print axioms Cslib.Complexity.LogReg.Tm.bounded_table
#print axioms Cslib.Complexity.LogReg.Tm.bounded_mul
#print axioms Cslib.Complexity.LogReg.Tm.bounded_div
#print axioms Cslib.Complexity.LogReg.Tm.bounded_mod
