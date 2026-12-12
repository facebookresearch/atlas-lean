/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.LinearLoop.EigenvectorWitness

/-!
# Eigenvector witness for nonterminating linear loops (tests)

The loop `while (x > 0) {x := x}` runs forever, and the loop `while (x > 0) {x := -x}`
terminates from every state, since `-1` has no positive eigenvalue.
-/

@[expose] public section

namespace HomogeneousLinearLoop.Tests

/-- The constant one-dimensional state `1`. -/
def one : Fin 1 → ℝ := fun _ => 1

/-- The identity update keeps the state `1` inside the guard `x > 0` forever. -/
theorem runsForever_one :
    RunsForever (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) one := by
  intro k i
  simp [Matrix.toLin'_one, one]

/-- The identity loop is nonterminating, through the eigenvector characterisation: every
eigenvector with nonnegative guard value has positive guard value. -/
theorem nonterminating_one :
    Nonterminating (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine ((nonterminating_eigenvector_witness _ _ one_pos).2 ?_).2
    ⟨1, one, ?_, runsForever_one⟩
  · intro μ v _ hv hBv i
    have hv0 : v ≠ 0 := hv.2
    rw [Matrix.one_mulVec] at hBv ⊢
    refine lt_of_le_of_ne (hBv i) fun h => hv0 ?_
    funext j
    rw [Subsingleton.elim j i, ← h, Pi.zero_apply]
  · refine Module.End.hasEigenvector_iff.2 ⟨?_, fun h => by simpa [one] using congrFun h 0⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_one, one_smul, LinearMap.id_apply]

/-- The loop `while (x > 0) {x := -x}` terminates from every state. -/
theorem not_nonterminating_neg_one :
    ¬ Nonterminating (-1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  obtain ⟨μ, v, hμ, hv, -⟩ := (nonterminating_eigenvector_witness _ _ one_pos).1 h
  have hv0 : v ≠ 0 := hv.2
  have heq := hv.apply_eq_smul
  rw [map_neg, Matrix.toLin'_one, LinearMap.neg_apply, LinearMap.id_apply] at heq
  have h0 : (μ + 1) • v = 0 := by
    rw [add_smul, one_smul, ← heq, neg_add_cancel]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · linarith
  · exact hv0 h1

end HomogeneousLinearLoop.Tests
