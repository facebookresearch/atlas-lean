/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MaximalPathSupports

/-! # Isolated vertices as maximal path supports -/

example (v : Fin 3) : Maximal (⊥ : SimpleGraph (Fin 3)).IsPathSupport {v} := by
  rw [SimpleGraph.maximal_isPathSupport_iff (by simp [SimpleGraph.neighborSet])]
  refine ⟨(⊥ : SimpleGraph (Fin 3)).connectedComponentMk v, ?_⟩
  ext w
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
