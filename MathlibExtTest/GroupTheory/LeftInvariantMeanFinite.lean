/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Perm
import MathlibExt.GroupTheory.LeftInvariantMeanFinite

/-! # Tests for the finite-group left-invariant mean -/

open BoundedContinuousFunction MetaMathlibExt WithTopology

namespace MathlibExtTest.LeftInvariantMeanFinite

private noncomputable def oneAtIdentity {G : Type*} [Group G] [DecidableEq G] :
    WithDiscreteTopology G →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun x ↦ if ofTopology x = 1 then 1 else 0) 1
    (fun _ ↦ by split <;> simp)

-- A nonconstant input checks that the identity contributes exactly once, and that the
-- resulting sum is divided by the whole group's cardinality, not merely normalized at 1.
example (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (LeftInvariantMean.ofFintype G).toPositiveLinearMap (oneAtIdentity (G := G)) =
      1 / (Fintype.card G : ℝ) := by
  rw [LeftInvariantMean.ofFintype_apply]
  simp [oneAtIdentity]

-- The public existence result requires no enumeration in the input.
example (G : Type*) [Group G] [Finite G] : Nonempty (LeftInvariantMean G) :=
  nonempty_leftInvariantMean_of_finite G

-- The construction applies to noncommutative finite groups, such as S₃.
example : Nonempty (LeftInvariantMean (Equiv.Perm (Fin 3))) :=
  nonempty_leftInvariantMean_of_finite _

-- The averaging mean of the existence statement evaluates the indicator of the identity to
-- `1 / |G|`.
example (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    ∃ m : LeftInvariantMean G,
      m.toPositiveLinearMap (oneAtIdentity (G := G)) = 1 / (Fintype.card G : ℝ) := by
  obtain ⟨m, hm⟩ := exists_leftInvariantMean_eq_average G
  exact ⟨m, by rw [hm]; simp [oneAtIdentity]⟩

end MathlibExtTest.LeftInvariantMeanFinite
