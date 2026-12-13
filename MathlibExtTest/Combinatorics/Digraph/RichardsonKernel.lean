/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.RichardsonKernel

namespace RichardsonKernelTest
open Digraph Digraph.Richardson Finset

-- A transitive orientation of K₃ has an odd *undirected* cycle, but its
-- directed kernel is the sink. A bare directed triangle has no kernel.
private abbrev order₃ := Digraph.mk' (fun a b : Fin 3 => decide (a < b))
private abbrev cycle₃ := Digraph.mk' (fun a b : Fin 3 => decide (b = a + 1))
example : oddRoots order₃ univ = ∅ ∧ oddRoots cycle₃ univ = univ := by decide +kernel
example : order₃.IsKernelPerfect := kernelPerfect_of_noOddCycle
  ((oddRoots_empty_iff order₃).mp (by decide +kernel))
example : solve order₃ [0, 1, 2] 3 univ = some {2} ∧ solve cycle₃ [0, 1, 2] 3 univ = none := by
  decide +kernel
example : ¬cycle₃.IsKernelPerfect := by
  intro h
  obtain ⟨K, good⟩ := h Set.univ
  classical
  let T := K.toFinset
  have valid : (∀ x ∈ T, ∀ y ∈ T, ¬cycle₃.Adj x y) ∧
      ∀ x ∉ T, ∃ y ∈ T, cycle₃.Adj x y := by simpa [T, Digraph.IsKernelOn] using good
  have none : ∀ F : Finset (Fin 3), ¬((∀ x ∈ F, ∀ y ∈ F, ¬cycle₃.Adj x y) ∧
      ∀ x ∉ F, ∃ y ∈ F, cycle₃.Adj x y) := by decide +kernel
  exact none _ valid

-- A lone vertex with a loop is an odd simple cycle of length one.
private abbrev loop₁ := Digraph.mk' (fun _ _ : Fin 1 => true)
example : ¬NoOddCycle loop₁ := by rw [← oddRoots_empty_iff]; decide +kernel

-- The converses fail: every induced subgraph of a bidirected clique has a
-- kernel (any singleton if nonempty) despite its directed odd cycles.
private abbrev clique₃ := Digraph.mk' (fun a b : Fin 3 => decide (a ≠ b))
example : clique₃.IsKernelPerfect ∧ ¬NoOddCycle clique₃ := by
  constructor
  · intro S; rcases S.eq_empty_or_nonempty with rfl | ⟨x, xm⟩
    · exact ⟨∅, by simp [Digraph.IsKernelOn]⟩
    · refine ⟨{x}, Set.singleton_subset_iff.mpr xm, ?_, ?_⟩
      · rintro a (rfl : a = x) b (rfl : b = a); simp [clique₃]
      · intro y _ no; exact ⟨x, rfl, by simpa [clique₃] using no⟩
  · rw [← oddRoots_empty_iff]; decide +kernel

-- On the bidirected triangle every singleton is a kernel. The even class is all three
-- vertices, so the solver rejects it even with full inventory and enough fuel.
example : solve clique₃ [0, 1, 2] 3 univ = none := by decide +kernel

-- The sink {2} absorbs both other vertices without sending an arc to either one.
example : remaining order₃ univ {2} = ∅ := by decide +kernel

-- Two terminal choices on the even cycle produce different valid kernels.
private abbrev cycle₄ := Digraph.mk' (fun a b : Fin 4 => decide (b = a + 1))
example : solve cycle₄ [0, 1, 2, 3] 4 univ = some {0, 2} ∧
    solve cycle₄ [1, 2, 3, 0] 4 univ = some {1, 3} := by decide +kernel
example : cycle₄.IsKernelOn Set.univ ({0, 2} : Set (Fin 4)) := by
  simpa using solve_sound cycle₄ (labels := [0, 1, 2, 3]) (k := 4) (S := univ)
    (K := {0, 2}) (by decide +kernel)

-- A terminal singleton 4 absorbs vertex 3. Removing the closed in-neighborhood
-- then requires two further rounds. One round must not report a partial answer.
private abbrev chain₅ := Digraph.mk' (fun a b : Fin 5 => decide (a.val + 1 = b.val))
example : solve chain₅ (List.finRange 5) 1 univ = none ∧
    solve chain₅ (List.finRange 5) 5 univ = some {0, 2, 4} := by decide +kernel
example : solve chain₅ [] 0 ∅ = some ∅ := by decide +kernel

end RichardsonKernelTest
