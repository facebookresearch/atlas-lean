/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StableSemialgebraicIsomorphism

namespace MathlibExtTest.GameTheory.StableSemialgebraicIsomorphism

open MathlibExt.GameTheory.StableSemialgebraicIsomorphism
open MathlibExt.AlgebraicGeometry.SemialgebraicTriviality TauCeti

private def point (a : ℝ) : Space where
  coordinates := Unit
  finite_coordinates := inferInstance
  carrier := {fun _ => a}
  semialgebraic := isSemialgebraic_singleton _

private def empty : Space where
  coordinates := Unit
  finite_coordinates := inferInstance
  carrier := ∅
  semialgebraic := isSemialgebraic_empty

/-- A free coordinate can be added or projected out, even from a singleton. -/
example : IsStablyIsomorphic (point 0) ((point 0).stabilize 1) :=
  isStablyIsomorphic_equivalence.symm (isStablyIsomorphic_stabilize (point 0) 1)

/-- Stabilization preserves the original coordinates and does not restrict the new ones. -/
example (a : ℝ) (y : Fin 2 → ℝ) :
    Sum.elim (fun _ : Unit => a) y ∈ ((point a).stabilize 2).carrier :=
  (productPoint ⟨(fun _ : Unit => a), Set.mem_singleton _⟩ ⟨y, Set.mem_univ _⟩).property

/-- An empty set cannot become stably isomorphic to a point, even after taking products. -/
example : ¬ IsStablyIsomorphic (empty.stabilize 2) (point 0) := by
  intro h
  obtain ⟨z, hz⟩ := h.nonempty_iff.mpr ⟨fun _ => 0, Set.mem_singleton _⟩
  exact hz.1

private noncomputable def pointHomeomorph (a b : ℝ) : (point a).carrier ≃ₜ (point b).carrier where
  toFun := fun _ => ⟨fun _ => b, Set.mem_singleton _⟩
  invFun := fun _ => ⟨fun _ => a, Set.mem_singleton _⟩
  left_inv x := Subtype.ext (Set.mem_singleton_iff.mp x.property).symm
  right_inv y := Subtype.ext (Set.mem_singleton_iff.mp y.property).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Semialgebraic homeomorphisms can change the underlying subset, not just the dimension. -/
example (a b : ℝ) : IsStablyIsomorphic (point a) (point b) := by
  apply Relation.EqvGen.rel
  refine .homeomorph (pointHomeomorph a b) ?_
  apply (isSemialgebraicOn_const (fun _ : Unit => b) (point a).semialgebraic).congr
  intro x hx
  exact (ambientMap_subtype (pointHomeomorph a b) ⟨x, hx⟩).symm

end MathlibExtTest.GameTheory.StableSemialgebraicIsomorphism
