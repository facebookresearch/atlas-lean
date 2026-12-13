/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike
meta import CSLibExt.Algorithms.Lean.Backtracking.Turnpike

/-! Exact cardinalities, impossible triangular data, and distinct mirror orientations. -/

namespace Cslib.Algorithms.Lean.Turnpike.TestsSolve

private def check : IO Unit := do
  let D : Multiset ℕ := ([7,5,2] : List ℕ)
  unless reconstruct 3 D == {{0,2,7},{0,5,7}} do throw (IO.userError "missing normalized points")
  unless reconstruct 0 0 == {∅} && reconstruct 1 0 == {{0}} && (reconstruct 2 0) == ∅ &&
      (reconstruct 2 ({0} : Multiset ℕ)) == ∅ &&
      (reconstruct 3 ({1,1,1} : Multiset ℕ)) == ∅ do
    throw (IO.userError "empty, multiplicity or positivity boundary")
#eval check

end Cslib.Algorithms.Lean.Turnpike.TestsSolve
