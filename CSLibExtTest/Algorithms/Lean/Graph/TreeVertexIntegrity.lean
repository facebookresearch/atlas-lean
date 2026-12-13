/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity

/-! Eight vertices on a path require two well-placed cuts to attain integrity four. -/

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsOptimizer

private def path : ℕ → Forest ℕ
  | 0 => .empty
  | k+1 => .plant k (path k)
private def check : IO Unit := do
  let (k,z) := solve (path 8)
  unless k == 2 && z.cut == {2,5} && z.cut.card+k == 4 do
    throw (IO.userError "taking a single center is not optimal")
  let (bound,empty) := solve (Forest.empty : Forest ℕ)
  unless bound == 0 && empty.cut == ∅ && empty.pack.isEmpty do throw (IO.userError "empty forest")
#eval check

end Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsOptimizer
