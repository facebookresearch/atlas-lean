/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.SuppressThrough

-- Removing the middle vertex of a two-edge path creates the direct edge.
example (G : Digraph ℕ) (h₀ : G.Adj 0 1) (h₁ : G.Adj 1 2) :
    (G.suppressThrough (· ≠ 1)).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  ⟨1, h₀, .single ⟨fun h => h rfl, h₁⟩⟩
