/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.HalfLadder

open HalfLadder Topology
open scoped unitInterval
noncomputable section

-- The top of one rung is the left endpoint of a top edge. After translating three
-- squares that same gluing is preserved. In the other composite the first rung moves.
example (n : ℕ) : advance 3 (edge n 0 1) = edge (n + 3) 2 0 := by
  apply Subtype.ext; change ((edge n 0 1).val.1 + 3, (edge n 0 1).val.2) = _
  simp [edge_rung, edge_top]

example (t : I) : retreat 3 (edge 2 0 t) = edge 0 0 t ∧
    advance 3 (retreat 3 (edge 2 0 t)) ≠ edge 2 0 t := by
  have h : retreat 3 (edge 2 0 t) = edge 0 0 t := by
    apply Subtype.ext; change (max ((edge 2 0 t).val.1 - 3) 0, (edge 2 0 t).val.2) = _
    simp [edge_rung]; norm_num
  refine ⟨h, fun eq ↦ ?_⟩; rw [h] at eq
  have he := congrArg (fun z : carrier ↦ z.val.1) eq
  change (edge 0 0 t).val.1 + 3 = (edge 2 0 t).val.1 at he
  norm_num [edge_rung] at he

-- This is Mathlib's classical CW structure on the planar subset, not a different
-- topology placed on the abstract vertex and edge labels.
example : letI := graph
    Infinite (RelCWComplex.cell carrier 0) ∧ Infinite (RelCWComplex.cell carrier 1) ∧
    IsEmpty (RelCWComplex.cell carrier 2) := by
  obtain ⟨⟨v⟩, ⟨e⟩, hi⟩ := graph_cells
  exact ⟨Infinite.of_injective v.symm v.symm.injective,
    Infinite.of_injective e.symm e.symm.injective, hi 0⟩

end
