/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Forest

/-! Joining siblings never adds an edge between them. Planting connects all child roots. -/

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsForest

private abbrev F : Forest ℕ := .plant 1 (.join (.plant 3 .empty) (.plant 5 .empty))
example : F.graph.Adj 1 5 ∧ ¬ F.graph.Adj 3 5 := by simp [Forest.graph,Forest.roots]
example : F.Valid ∧ F.verts = {1,3,5} := by simp [Forest.Valid,Forest.verts]
example : ¬ (Forest.plant 1 F).Valid := by simp [Forest.Valid,Forest.verts]

end Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsForest
