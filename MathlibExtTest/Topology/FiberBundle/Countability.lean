/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Constructions
public import MathlibExt.Topology.FiberBundle.Countability

/-!
# Tests for second countability of total spaces

The instance applies to the tangent bundle of a second-countable manifold modelled on a Euclidean
space, and to trivial bundles.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace MathlibExtTest.Topology.FiberBundle.Countability

-- Instance search: tangent bundles of manifolds modelled on `ℝⁿ` with a second-countable topology.
example {n : ℕ} {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] :
    SecondCountableTopology (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M) :=
  inferInstance

-- Instance search: the trivial bundle with fiber `ℝ` over a second-countable base.
example {B : Type*} [TopologicalSpace B] [SecondCountableTopology B] :
    SecondCountableTopology (TotalSpace ℝ (Trivial B ℝ)) :=
  inferInstance

end MathlibExtTest.Topology.FiberBundle.Countability
