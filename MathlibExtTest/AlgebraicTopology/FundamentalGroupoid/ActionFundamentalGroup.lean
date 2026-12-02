/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.ActionFundamentalGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the fundamental group of a group action
-/

open MathlibExt MathlibExt.ActionFundamentalGroup

-- A group acting by homeomorphisms on the real line (a simply connected space): the fundamental
-- group of the action is the group itself.
example (G : Type) [Group G] [MulAction G ℝ] [ContinuousConstSMul G ℝ] (x : ℝ) :
    Nonempty (ActionFundamentalGroup G x ≃* G) :=
  ⟨holonomyEquiv G x⟩

-- The holonomy of a product is the product of the holonomies.
example (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (x : X) (a b : ActionFundamentalGroup G x) : (a * b).1 = a.1 * b.1 :=
  rfl

-- An element whose holonomy is trivial comes from a loop at the base point.
example (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (x : X) (a : ActionFundamentalGroup G x) (ha : a.1 = 1) :
    ∃ l : FundamentalGroup X x, ofFundamentalGroup G x l = a := by
  have : a ∈ (ofFundamentalGroup G x).range := by
    rw [range_ofFundamentalGroup]
    exact ha
  exact this

-- For a trivial group, the fundamental group of the action is the fundamental group.
example (G X : Type) [Group G] [Subsingleton G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (x : X) : Function.Bijective (ofFundamentalGroup G x) :=
  ofFundamentalGroup_bijective G x

-- In a path connected space all base points give isomorphic fundamental groups of the action, by
-- isomorphisms commuting with the holonomy.
example (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [PathConnectedSpace X] (x y : X) (a : ActionFundamentalGroup G x) :
    (changeBaseEquivOfPathConnected G x y a).1 = a.1 :=
  rfl

-- The inclusion of the fundamental group is multiplicative.
example (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (x : X) (a b : FundamentalGroup X x) :
    ofFundamentalGroup G x (a * b) = ofFundamentalGroup G x a * ofFundamentalGroup G x b :=
  map_mul _ a b

-- In a simply connected space an element is determined by its holonomy.
example (G : Type) [Group G] [MulAction G ℝ] [ContinuousConstSMul G ℝ] (x : ℝ)
    (a b : ActionFundamentalGroup G x) (h : a.1 = b.1) : a = b :=
  holonomy_injective G x h

-- Changing the base point along `γ` and back along `γ⁻¹` is the identity.
example (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {x y : X} (γ : Path.Homotopic.Quotient x y) (a : ActionFundamentalGroup G x) :
    (changeBaseEquiv γ).symm (changeBaseEquiv γ a) = a :=
  (changeBaseEquiv γ).symm_apply_apply a

-- For a trivial group, going to the fundamental group of the action and back is the identity.
example (G X : Type) [Group G] [Subsingleton G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (x : X) (a : FundamentalGroup X x) :
    (ofFundamentalGroupEquiv G x).symm (ofFundamentalGroup G x a) = a :=
  (ofFundamentalGroupEquiv G x).symm_apply_apply a
