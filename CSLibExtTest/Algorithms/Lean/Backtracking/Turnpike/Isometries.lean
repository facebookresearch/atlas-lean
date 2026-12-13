/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Isometries
meta import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Isometries

/-! Normalization is not reflection quotienting. -/

namespace Cslib.Algorithms.Lean.Turnpike.TestsIsometries

private def check : IO Unit := do
  unless normalize {-3,-2,1} == {0,1,4} && representatives 3 ([1,3,4] : List ℕ) == {{0,1,4}} do
    throw (IO.userError "wrong representative or translation")
#eval check

end Cslib.Algorithms.Lean.Turnpike.TestsIsometries
