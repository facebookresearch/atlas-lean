/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OddCycleTransversalCompression

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression.Tests

open MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal
open MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression

variable {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}

/-- Every vertex outside `Z` has an entry-to-exit arc of capacity one. -/
example (C R : Finset (Outside i Z)) (v : Outside i Z) :
    splitCapacity i Z C R (.inl (v, false)) (.inl (v, true)) = 1 := by
  simp [splitCapacity]

/-- Nothing has positive capacity out of the sink. -/
example (C R : Finset (Outside i Z)) (b : SplitVertex i Z) :
    splitCapacity i Z C R (.inr true) b = 0 := by
  rcases b with ⟨v, _ | _⟩ | _ | _ <;> rfl

/-- The parts of a guess lie in `Z`. -/
example (g : Guess i Z) (c : Fin 3) : part g c ⊆ Z :=
  Finset.filter_subset _ _

/-- A guess with empty coloured parts forces no vertex to change or keep its colour. -/
example (g : Guess i Z) (f : (Remaining i Z).Coloring (Fin 2))
    (h1 : part g 1 = ∅) (h2 : part g 2 = ∅) : change g f = ∅ ∧ retain g f = ∅ := by
  simp [change, retain, neighbours, h1, h2]

/-- The zero flow is a flow, of value zero. -/
example (C R : Finset (Outside i Z)) :
    IsFlow C R (fun _ _ ↦ 0) ∧
      flowValue (fun _ _ ↦ 0 : SplitVertex i Z → SplitVertex i Z → ℕ) = 0 :=
  ⟨⟨fun _ _ ↦ Nat.zero_le _, fun _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ rfl⟩, by simp [flowValue]⟩

/-- A vertex is in the flow separator exactly when its entry is residual-reachable and its exit
is not. -/
example (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ)
    (v : Outside i Z) :
    v ∈ flowSeparator C R f ↔
      ResidualReachable C R f (.inl (v, false)) ∧ ¬ ResidualReachable C R f (.inl (v, true)) := by
  simp [flowSeparator]

/-- The source is residual-reachable. -/
example (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) :
    ResidualReachable C R f (.inr false) :=
  Relation.ReflTransGen.refl
