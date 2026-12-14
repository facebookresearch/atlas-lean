/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny

/-! The solver returns an attaining vote order, or rejects malformed rankings. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsKemeny

private def checkSolve : IO Unit := do
  unless solve 3 [[1,0,2],[1,0,2],[0,1,2]] == some (1,[1,0,2]) do
    throw (IO.userError "score or order")
  unless (solve 3 [[0,1,1]]).isNone && (solve 2 [[0,2]]).isNone && (solve 2 [[1]]).isNone do
    throw (IO.userError "incomplete or repeated candidate accepted")
  unless solve 0 [[],[]] == some (0,[]) do throw (IO.userError "empty permutation")
#eval checkSolve

end Cslib.Algorithms.Lean.Kemeny.TestsKemeny
