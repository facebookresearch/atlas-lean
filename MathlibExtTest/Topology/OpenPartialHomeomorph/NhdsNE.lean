/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.OpenPartialHomeomorph.NhdsNE

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Tests for open partial homeomorphisms and punctured neighbourhoods
-/

@[expose] public section

open Filter Topology

namespace MathlibExtTest.Topology.OpenPartialHomeomorph.NhdsNE

-- The general statement, for any open partial homeomorphism and point of its source.
example {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (e : OpenPartialHomeomorph α β)
    {x : α} (hx : x ∈ e.source) : Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) :=
  e.tendsto_nhdsNE hx

-- A translation of `ℝ`, as an open partial homeomorphism defined everywhere, sends punctured
-- neighbourhoods of `0` to punctured neighbourhoods of `1`.
example : Tendsto (fun x : ℝ ↦ x + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
  have h := (Homeomorph.addRight (1 : ℝ)).toOpenPartialHomeomorph.tendsto_nhdsNE
    (x := 0) (by simp)
  simpa using h

end MathlibExtTest.Topology.OpenPartialHomeomorph.NhdsNE
