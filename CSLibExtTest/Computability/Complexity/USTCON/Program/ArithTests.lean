/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Arith
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Arith

/-! Tests for terms over a read-only input and the arithmetic terms. -/

namespace Cslib.Complexity.USTCON.Program.Tests

open Tm

#guard eval mulT [] ![6, 7] = 42
#guard eval divT [] ![17, 5] = 3
#guard eval modT [] ![17, 5] = 2
#guard eval divT [] ![17, 0] = 0
#guard eval modT [] ![17, 0] = 17
#guard eval powT [] ![3, 4] = 81
#guard eval clogT [] ![9] = 4
#guard eval clogT [] ![8] = 3
#guard eval clogT [] ![1] = 0
#guard eval eqT [] ![4, 4] = 1
#guard eval eqT [] ![4, 5] = 0
#guard eval (table (· * 10) 5) [] ![3] = 30
#guard eval (table (· * 10) 5) [] ![7] = 0
#guard eval (app mulT ![len, read (const 1)]) [true, true, false] = 3
#guard eval (lett (const 5) (add (v 0) (v 0))) [] ![] = 10

end Cslib.Complexity.USTCON.Program.Tests

#print axioms Cslib.Complexity.USTCON.Program.Tm.eval_clogT
#print axioms Cslib.Complexity.USTCON.Program.Tm.bounded_clogT
#print axioms Cslib.Complexity.USTCON.Program.Tm.bounded_table
#print axioms Cslib.Complexity.USTCON.Program.Tm.bounded_app
