/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SuspensionBasis

open SuspensionBasis MetaMathlibExt
open scoped unitInterval

-- The two poles remain distinct; the reference segment is not collapsed to a point.
example {X : Type} [TopologicalSpace X] (x y : X) : project (x, 0) ≠ project (y, 1) :=
  fun e ↦ zero_ne_one ((project_eq ..).mp e).1

-- For a path-connected base every meridian circuit dies, and the basis calculation
-- rules out any missing loops, not just those individually named by a point.
example {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ x : X) :
    circuit x₀ x = 1 ∧ Subsingleton (FundamentalGroup (Suspension X) (project (x₀, 0))) := by
  refine ⟨(circuit_of_joined x₀ (PathConnectedSpace.joined x x₀)).trans (circuit_self x₀), ?_⟩
  obtain ⟨e, _⟩ := component_basis x₀
  have : IsEmpty {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀} :=
    ⟨fun c ↦ c.2 (Subsingleton.elim ..)⟩
  exact e.symm.injective.subsingleton
