/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Cap
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Cap

/-! Cutting one branch point separates all of its surviving leaves. -/

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsCap

private abbrev F : Forest ℕ := .plant 1 (.join (.plant 4 .empty) (.plant 8 .empty))
private def check : IO Unit := do
  unless (sweep 0 F).cut == F.verts && (sweep 1 F).cut == {1} && (sweep 3 F).cut == ∅ do
    throw (IO.userError "singleton, intermediate or full component cap")
#eval check

end Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsCap
