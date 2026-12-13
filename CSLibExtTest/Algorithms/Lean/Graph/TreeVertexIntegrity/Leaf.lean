/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Leaf

/-! Attach to an interior vertex, not the old root, while preserving every original edge. -/

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsLeaf

private abbrev F : Forest ℕ := .plant 2 (.plant 7 .empty)
private abbrev H := Forest.hang 7 12 F
example : H.graph.Adj 2 7 ∧ H.graph.Adj 7 12 ∧ ¬ H.graph.Adj 2 12 := by
  simp [H,Forest.hang,Forest.graph,Forest.roots]

end Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsLeaf
