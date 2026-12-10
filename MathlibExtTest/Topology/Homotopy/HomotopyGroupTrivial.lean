/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Tests for maps of homotopy groups and trivial homotopy groups

These examples check functoriality of the induced maps, transport triviality along a
homeomorphism, and compute the homotopy groups of a Euclidean space, of a ball, of a star-shaped
union of two segments and of a point.
-/

@[expose] public section

open Metric
open scoped Topology

namespace MathlibExtTest.Topology.Homotopy.HomotopyGroupTrivial

-- The identity induces the identity, and maps compose.
example {X : Type*} [TopologicalSpace X] (x : X) :
    HomotopyGroup.mapOfEq (N := Fin 3) (ContinuousMap.id X) (x := x) rfl = id :=
  HomotopyGroup.mapOfEq_id

example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    HomotopyGroup.mapOfEq (N := Fin 2) (g.comp f) (x := x) rfl =
      HomotopyGroup.mapOfEq g rfl ∘ HomotopyGroup.mapOfEq f rfl :=
  HomotopyGroup.mapOfEq_comp g f rfl rfl

-- The induced map on second homotopy groups is multiplicative.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X)
    (a b : π_ 2 X x) :
    HomotopyGroup.mapOfEq f rfl (a * b) =
      HomotopyGroup.mapOfEq f rfl a * HomotopyGroup.mapOfEq f rfl b :=
  (HomotopyGroup.mapOfEqMonoidHom f rfl).map_mul a b

-- A homeomorphism induces an isomorphism of the second homotopy groups.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    π_ 2 X x ≃* π_ 2 Y (e x) :=
  e.homotopyGroupMulEquiv (Fin 2) x

-- All homotopy groups of the Euclidean plane are trivial.
example (a : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Subsingleton (π_ n (EuclideanSpace ℝ (Fin 2)) a) :=
  subsingleton_homotopyGroup_of_module _ a

-- A space homeomorphic to a real normed space has trivial homotopy groups.
example {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X ≃ₜ E) (x : X) (n : ℕ) : Subsingleton (π_ n X x) :=
  (e.subsingleton_homotopyGroup_iff (Fin n) x).2 (subsingleton_homotopyGroup_of_module E (e x))

-- All homotopy groups of a closed ball are trivial.
example (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (x : closedBall c r) (n : ℕ) :
    Subsingleton (π_ n (closedBall c r) x) :=
  (convex_closedBall c r).subsingleton_homotopyGroup x

-- The union of the two coordinate axes of the plane is star-convex about the origin, though not
-- convex, so its homotopy groups based at the origin are trivial.
example (n : ℕ) :
    Subsingleton (π_ n ({p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0} : Set (ℝ × ℝ)) ⟨0, Or.inl rfl⟩) := by
  refine StarConvex.subsingleton_homotopyGroup ?_ _
  rintro p hp a b - - hab
  rcases hp with hp | hp <;> simp [hp]

-- The homotopy groups of a point are trivial.
example (n : ℕ) : Subsingleton (π_ n Unit ()) := inferInstance

end MathlibExtTest.Topology.Homotopy.HomotopyGroupTrivial
