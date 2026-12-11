/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Combinatorics.Graph.CubicGenerator

/-! # Parallel edges in the theta graph and the L expansion -/

@[expose] public section

namespace EndpointMapMultigraph.FiniteMultigraphTest

open FiniteMultigraph

private abbrev theta : FiniteMultigraph :=
  ⟨Bool, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ => false, fun _ => true⟩

example : IsTheta theta := ⟨rfl, by decide, fun _ => by decide⟩

-- Subdividing one of the three parallel edges and doubling the middle edge leaves the other
-- two parallel edges intact. The result has four vertices and six distinct edge identities.
private abbrev expanded : FiniteMultigraph :=
  ⟨Bool ⊕ Fin 2, Fin 6, inferInstance, inferInstance, inferInstance, inferInstance,
    ![.inl false, .inl false, .inl false, .inr 0, .inr 0, .inr 1],
    ![.inl true, .inl true, .inr 0, .inr 1, .inr 1, .inl true]⟩

example : IsHLExpansion theta expanded := by
  refine ⟨Equiv.refl _, Or.inr ⟨2, ?_⟩⟩
  decide

end EndpointMapMultigraph.FiniteMultigraphTest
