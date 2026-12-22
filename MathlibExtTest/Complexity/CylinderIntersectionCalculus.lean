/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CylinderIntersectionCalculus

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

-- The empty rectangle works even if Alice has no possible input.
example (Y : Type*) : ∃ R : Rectangle Empty Y, R.points = ∅ := by
  apply (two_cylinders_iff_rectangle ∅).mp
  exact ⟨∅, Set.univ, by simp, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

-- Intersecting with the unrestricted input space does not require inhabited coordinates.
example {k : ℕ} {X : Fin k → Type*} {S : Set ((i : Fin k) → X i)} (h : IsCylinderIntersection X S) :
    IsCylinderIntersection X (S ∩ Set.univ) :=
  cylinder_intersection_closed h ⟨fun _ => Set.univ, fun _ => by simp⟩
