/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AffineDynkinAdjacencyForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for simply laced affine Dynkin diagrams via the adjacency form

The two-vertex graph with two parallel edges (affine `A₁`) has form `(x₀ - x₁)²`, which is
nonnegative and vanishes at `(1, 1)`, so it is affine. The single vertex (finite `A₁`) has form
`x₀²`, which vanishes only at `0`, so it is not.
-/

public section

open Matrix

/-- The form of the two-vertex graph with two parallel edges is `(x₀ - x₁)²`. -/
example (x : Fin 2 → ℤ) :
    adjacencyQuadraticForm !![0, 2; 2, 0] x = ((x 0 - x 1 : ℤ) : ℚ) ^ 2 := by
  simp [adjacencyQuadraticForm, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.ofNat_apply]
  ring

/-- The two-vertex graph with two parallel edges is affine Dynkin. -/
example : IsSimplyLacedAffineDynkin !![0, 2; 2, 0] := by
  have hq : ∀ x : Fin 2 → ℤ,
      adjacencyQuadraticForm !![0, 2; 2, 0] x = ((x 0 - x 1 : ℤ) : ℚ) ^ 2 := by
    intro x
    simp [adjacencyQuadraticForm, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.ofNat_apply]
    ring
  refine ⟨?_, ?_, ?_, fun x => by rw [hq]; positivity, ⟨fun _ => 1, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i; fin_cases i <;> rfl
  · have hadj : (underlyingSimpleGraph !![0, 2; 2, 0]).Adj 0 1 := by
      simp [underlyingSimpleGraph]
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun j => ?_⟩
    fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
  · intro h; simpa using congrFun h 0
  · rw [hq]; simp

/-- The single vertex is not affine Dynkin: its form vanishes only at `0`. -/
example : ¬ IsSimplyLacedAffineDynkin (0 : Matrix (Fin 1) (Fin 1) ℕ) := by
  rintro ⟨-, -, -, -, x, hx, hq⟩
  apply hx
  have h : ((x 0 : ℤ) : ℚ) ^ 2 = 0 := by
    have : adjacencyQuadraticForm (0 : Matrix (Fin 1) (Fin 1) ℕ) x = ((x 0 : ℤ) : ℚ) ^ 2 := by
      simp [adjacencyQuadraticForm, dotProduct, mulVec, Matrix.sub_apply,
        Matrix.ofNat_apply]
      ring
    rw [← this, hq]
  funext i
  fin_cases i
  simpa using h
