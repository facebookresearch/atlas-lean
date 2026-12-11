/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Main
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Main

/-! Tests for the decider of undirected s-t connectivity as a term and as a register program.

The evaluator of terms keeps loop accumulators as functions, so its running time grows
exponentially with the number of loop rounds; the tests evaluate the plain functions the terms
are proved equal to, not the terms on encoded instances. -/

namespace Cslib.Complexity.USTCON.Program.Tests

-- Labels as numbers, and label sequences as digits in base `d²`.
#guard labNum 3 (1, 2) = 5
#guard labOfNum (d := 3) (by decide) 5 = (1, 2)
#guard digitLabels (d := 2) (by decide) 3 (1 + 4 * 2 + 16 * 3) = [(0, 1), (1, 0), (1, 1)]
#guard labelsNum 2 [(0, 1), (1, 0), (1, 1)] = 1 + 4 * 2 + 16 * 3

-- Numeric walks follow the digits of `u` from the least significant one.
#guard walkFold (fun V L => 10 * V + L) 4 (1 + 4 * 2 + 16 * 3) 0 3 = 123

-- The search flag.
#guard searchFound (fun u => if u = 3 then 1 else 0) 3 = 0
#guard searchFound (fun u => if u = 3 then 1 else 0) 4 = 1

-- The total size bound grows with the input length.
#guard sizeBound 2 0 < sizeBound 2 1

end Cslib.Complexity.USTCON.Program.Tests

#print axioms Cslib.Complexity.USTCON.Program.exists_program_ustcon
#print axioms Cslib.Complexity.USTCON.Program.mem_LogSpace_ustcon
#print axioms Cslib.Complexity.USTCON.Program.eval_mainT
#print axioms Cslib.Complexity.USTCON.Program.bounded_mainT
#print axioms Cslib.Complexity.USTCON.Program.polyBound_totalBound
#print axioms Cslib.Complexity.USTCON.Program.Tm.exists_program
#print axioms Cslib.Complexity.USTCON.Program.eval_rotT
#print axioms Cslib.Complexity.USTCON.Program.bounded_rotT
