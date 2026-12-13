/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Packing
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Packing

/-! An oversized child witness cannot be reused for the parent witness. -/

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsPacking

private abbrev F : Forest ℕ := .plant 0 (.plant 1 (.plant 2 (.plant 3 .empty)))
private def check : IO Unit := do
  let z := sweep 1 F
  unless z.cut == {0,2} && z.pack == [{0,1},{2,3}] && z.active == ∅ do
    throw (IO.userError "wrong or overlapping lower-bound pieces")
#eval check

end Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsPacking
