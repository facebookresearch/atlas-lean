/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.DSeparationGraphoid
public import CSLibExtTest.MachineLearning.GraphicalModels.DSeparationTests

/-!
# Tests for composition and weak transitivity of d-separation

* Composition applies repeatedly: `S` d-separates `A` from a union of three sets once it
  d-separates `A` from each of them.
* Weak transitivity on the collider `0 → 2 ← 1` of the d-separation tests: the empty set
  d-separates the parents, and each parent is adjacent to the common child `2`, so weak
  transitivity forces `{2}` not to d-separate the parents. This is the direct computation of
  `DSeparationTests`, obtained here from the lemma.
-/

namespace Cslib.MachineLearning.DSeparationGraphoidTests

open Cslib.MachineLearning GraphicalModels DSeparationTests

example {V : Type*} {G : Digraph V} {A B C D : Set V} {S : Finset V} (hB : DSeparated G A B S)
    (hC : DSeparated G A C S) (hD : DSeparated G A D S) : DSeparated G A (B ∪ C ∪ D) S :=
  (hB.union_right hC).union_right hD

/-- The single edge `0 → 2` of the collider is a trail that is active given `∅`. -/
theorem not_dSeparated_collider_zero_two : ¬DSeparated collider {0} {2} ∅ := by
  intro h
  have h02 : collider.toSimpleGraphInclusive.Adj 0 2 := by
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨by decide, .inl ⟨.inl rfl, rfl⟩⟩
  exact h 0 rfl 2 rfl (.cons h02 .nil)
    ⟨fun ⟨_, hq, _⟩ => by simp at hq, fun _ => by simp, by simp [Trail.ActiveFrom]⟩

/-- The single edge `2 ← 1` of the collider is a trail that is active given `∅`. -/
theorem not_dSeparated_collider_two_one : ¬DSeparated collider {2} {1} ∅ := by
  intro h
  have h21 : collider.toSimpleGraphInclusive.Adj 2 1 := by
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨by decide, .inr ⟨.inr rfl, rfl⟩⟩
  exact h 2 rfl 1 rfl (.cons h21 .nil)
    ⟨fun ⟨_, hq, _⟩ => by simp at hq, fun _ => by simp, by simp [Trail.ActiveFrom]⟩

/-- Conditioning on the common child connects the two parents, by weak transitivity. -/
example : ¬DSeparated collider {0} {1} {2} := by
  intro h
  rcases dSeparated_collider.weak_transitivity (k := 2) (by rwa [Finset.insert_empty]) with
    h' | h'
  · exact not_dSeparated_collider_zero_two h'
  · exact not_dSeparated_collider_two_one h'

end Cslib.MachineLearning.DSeparationGraphoidTests
