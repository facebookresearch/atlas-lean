/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Decider
public meta import CSLibExt.Computability.Complexity.USTCON.Program.Decider

/-! Tests for the walk and search terms and the decider. `Tm.eval` keeps loop accumulators as
functions, so evaluating a loop costs exponentially many steps in its round count: the terms are
evaluated only on the empty input, where their loops run at most one round; otherwise the tests
check the plain functions the eval lemmas reduce the terms to. -/

namespace Cslib.Complexity.USTCON.Program.SearchTests

open Cslib.Complexity.LogReg

open Cslib.Complexity.USTCON.Program Tm

-- Numeric walks follow the digits of `u` from the least significant one.
#guard walkFold (fun V L => 10 * V + L) 4 (1 + 4 * 2 + 16 * 3) 0 3 = 123
#guard walkFold (fun V L => 10 * V + L) 4 (1 + 4 * 2 + 16 * 3) 0 0 = 0

-- The search flag.
#guard searchFound (fun u => if u = 3 then 1 else 0) 3 = 0
#guard searchFound (fun u => if u = 3 then 1 else 0) 4 = 1
#guard searchFound (fun _ => 1) 0 = 0

-- The size parameters as terms, on the empty input.
#guard eval (levelsT 2) [] ![] = numLevels 2 2 0
#guard eval (walkLenT 2) [] ![numLevels 2 2 0] = walkLength 2 2 0

end Cslib.Complexity.USTCON.Program.SearchTests

#print axioms Cslib.Complexity.USTCON.Program.eval_walkT
#print axioms Cslib.Complexity.USTCON.Program.eval_searchT
#print axioms Cslib.Complexity.USTCON.Program.bounded_searchT
#print axioms Cslib.Complexity.USTCON.Program.walkFold_enc
