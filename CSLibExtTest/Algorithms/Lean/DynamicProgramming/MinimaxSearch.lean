/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch
import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Algebra.Order.Field.Rat

/-! The unique minimizing root need not be the median. Tolls can be fractional or zero. -/

namespace Cslib.Algorithms.Lean.MinimaxSearch.TestsSolve

private def check : IO Unit := do
  let keys := [10,20,30,40,50]; let toll := fun x : ℕ => if x = 50 then 2 else 1
  let (k,T) := solve toll keys
  let .node q _ _ := T | throw (IO.userError "missing root")
  unless k == 3 && q == 40 do throw (IO.userError "median root costs four, optimum three")
  let some bad := worstTarget toll keys T | throw (IO.userError "missing worst target")
  unless bill toll bad T == k do throw (IO.userError "wrong adversarial witness")
  let rat := fun x : ℕ => if x = 4 then (3/2 : Rat) else (1/4 : Rat)
  unless (solve rat [1,4]).1 == 7/4 do throw (IO.userError "fractional toll")
  unless (solve (fun _ : ℕ => 0) keys).1 == 0 && (solve toll []).1 == 0 do
    throw (IO.userError "zero and empty cases")
#eval check

end Cslib.Algorithms.Lean.MinimaxSearch.TestsSolve
