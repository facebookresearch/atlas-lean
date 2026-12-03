/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.Combinatorics.Enumerative.NoncrossingEndpoint

/-! # Tests for finite chord constraints and endpoint distance -/

namespace NoncrossingEndpointTest

open NoncrossingEndpoint

-- The outer chord shortens the endpoint-to-endpoint path to one edge.
private abbrev outer : Finset (Fin 4 × Fin 4) := {(0,3)}

example : Admissible outer := by simp [Admissible, outer, Finset.mem_singleton]
example : ¬ Admissible ({(0,1)} : Finset (Fin 4 × Fin 4)) := by
  simp [Admissible, Finset.mem_singleton]
example : ¬ Admissible ({(0,2),(1,3)} : Finset (Fin 4 × Fin 4)) := by
  simp [Admissible, Finset.mem_insert, Finset.mem_singleton]
example : ¬ Admissible ({(0,2),(0,3)} : Finset (Fin 4 × Fin 4)) := by
  simp [Admissible, Finset.mem_insert, Finset.mem_singleton]
example : distance 4 outer = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  change (0 : Fin 4) ≠ Fin.last 3 ∧ _
  exact ⟨by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩

-- A single chord is not a stack of size two. The nested pair on five points is.
example : ¬ StackBound 2 outer := by unfold StackBound; decide +kernel
example : StackBound 2 ({(0,4),(1,3)} : Finset (Fin 5 × Fin 5)) := by
  unfold StackBound; decide +kernel
example : ¬ StackBound 3 ({(0,4),(1,3)} : Finset (Fin 5 × Fin 5)) := by
  unfold StackBound; decide +kernel
example (r d : ℕ) : count r 0 d = 0 := count_zero _ _
example (A : Finset (Fin 1 × Fin 1)) : distance 1 A = 0 := distance_one A

end NoncrossingEndpointTest
