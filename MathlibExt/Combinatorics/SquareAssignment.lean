/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Birkhoff

/-!
# Square assignment: permutation assignments attain the fractional extrema

A *square assignment problem* has a finite set `n` of agents, the same finite set `n` of jobs
(one job per agent, every job filled) and an arbitrary real valuation matrix `v`, where `v i j`
is the value of giving job `j` to agent `i`. Its LP relaxation, the *assignment polytope*, is the
set `doublyStochastic ℝ n` of nonnegative matrices with every row and column sum equal to one,
and the (linear) value of a fractional assignment `X` is `∑ i, ∑ j, v i j * X i j`.

By Birkhoff's theorem (Birkhoff, *Tres observaciones sobre el álgebra lineal*, 1946,
pp. 147–151; Mathlib's `exists_eq_sum_perm_of_mem_doublyStochastic` and
`doublyStochastic_eq_convexHull_permMatrix`), every doubly stochastic matrix is a convex
combination of permutation matrices. Linearity of the value then gives the integrality statement
proved here, for arbitrary real (possibly negative) valuations and with no optimality premise:

* `exists_perm_assignmentValue_le`: every fractional assignment is weakly beaten by some
  permutation;
* `exists_perm_le_assignmentValue`: the cost (minimization) form;
* `exists_permMatrix_isMaxOn`, `exists_permMatrix_isMinOn`: the LP maximum and minimum over the
  assignment polytope are attained at a permutation matrix, which is itself a feasible point.

Scope. This is the *square* (balanced, complete bipartite) case only. It is not the general
rectangular or incomplete bipartite matching polytope, it says nothing about non-bipartite
graphs, and it makes no claim about an algorithm or its running time: the permutation is obtained
by maximizing over all `n!` permutations.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SquareAssignment

open Finset Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Value of a fractional assignment.** The linear objective `∑ i, ∑ j, v i j * X i j` of the
assignment LP with valuation matrix `v`, evaluated at the (fractional) assignment `X`. -/
def assignmentValue (v X : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, v i j * X i j

/-- **Value of an integral assignment.** Agent `i` receives job `σ i`. -/
def permValue (v : Matrix n n ℝ) (σ : Equiv.Perm n) : ℝ :=
  ∑ i, v i (σ i)

/-- The LP value of a permutation matrix is the value of the corresponding assignment. -/
theorem assignmentValue_permMatrix (v : Matrix n n ℝ) (σ : Equiv.Perm n) :
    assignmentValue v (σ.permMatrix ℝ) = permValue v σ := by
  simp [assignmentValue, permValue, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

omit [DecidableEq n] in
/-- The assignment value is linear in the fractional assignment. -/
theorem assignmentValue_sum_smul {ι : Type*} [Fintype ι] (v : Matrix n n ℝ) (w : ι → ℝ)
    (P : ι → Matrix n n ℝ) :
    assignmentValue v (∑ k, w k • P k) = ∑ k, w k * assignmentValue v (P k) := by
  simp only [assignmentValue, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- A convex combination of permutation values is at most the best permutation value. -/
private theorem weighted_le_max (v : Matrix n n ℝ) (w : Equiv.Perm n → ℝ) (hw0 : ∀ σ, 0 ≤ w σ)
    (hw1 : ∑ σ, w σ = 1) :
    ∃ σ : Equiv.Perm n, (∀ τ, permValue v τ ≤ permValue v σ) ∧
      ∑ τ, w τ * permValue v τ ≤ permValue v σ := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image univ (permValue v) univ_nonempty
  refine ⟨σ, fun τ => hσ τ (mem_univ τ), ?_⟩
  calc ∑ τ, w τ * permValue v τ ≤ ∑ τ, w τ * permValue v σ :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hσ τ (mem_univ τ)) (hw0 τ)
    _ = permValue v σ := by rw [← sum_mul, hw1, one_mul]

/-- A convex combination of permutation values is at least the cheapest permutation value. -/
private theorem min_le_weighted (v : Matrix n n ℝ) (w : Equiv.Perm n → ℝ) (hw0 : ∀ σ, 0 ≤ w σ)
    (hw1 : ∑ σ, w σ = 1) :
    ∃ σ : Equiv.Perm n, (∀ τ, permValue v σ ≤ permValue v τ) ∧
      permValue v σ ≤ ∑ τ, w τ * permValue v τ := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image univ (permValue v) univ_nonempty
  refine ⟨σ, fun τ => hσ τ (mem_univ τ), ?_⟩
  calc permValue v σ = ∑ τ, w τ * permValue v σ := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ τ, w τ * permValue v τ :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hσ τ (mem_univ τ)) (hw0 τ)

/-- The value of a doubly stochastic matrix is the weighted average of permutation values in a
Birkhoff decomposition. -/
private theorem assignmentValue_eq_weighted (v : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ doublyStochastic ℝ n) :
    ∃ w : Equiv.Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      assignmentValue v X = ∑ τ, w τ * permValue v τ := by
  obtain ⟨w, hw0, hw1, hXw⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hX
  refine ⟨w, hw0, hw1, ?_⟩
  rw [← hXw, assignmentValue_sum_smul]
  simp only [assignmentValue_permMatrix]

/-- **Integral assignments dominate fractional ones (maximization).** For an arbitrary real
valuation matrix `v` and any fractional assignment `X` in the assignment polytope, some
permutation `σ` has value at least the fractional value of `X`. The permutation can be chosen
as a best permutation, independent of `X`. -/
theorem exists_perm_assignmentValue_le (v : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ doublyStochastic ℝ n) :
    ∃ σ : Equiv.Perm n, assignmentValue v X ≤ permValue v σ := by
  obtain ⟨w, hw0, hw1, hval⟩ := assignmentValue_eq_weighted v hX
  obtain ⟨σ, -, hσ⟩ := weighted_le_max v w hw0 hw1
  exact ⟨σ, hval ▸ hσ⟩

/-- **Integral assignments dominate fractional ones (cost form).** For an arbitrary real cost
matrix `v` and any fractional assignment `X` in the assignment polytope, some permutation has
cost at most the fractional cost of `X`. -/
theorem exists_perm_le_assignmentValue (v : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ doublyStochastic ℝ n) :
    ∃ σ : Equiv.Perm n, permValue v σ ≤ assignmentValue v X := by
  obtain ⟨w, hw0, hw1, hval⟩ := assignmentValue_eq_weighted v hX
  obtain ⟨σ, -, hσ⟩ := min_le_weighted v w hw0 hw1
  exact ⟨σ, hval ▸ hσ⟩

/-- **The assignment LP maximum is attained at a permutation matrix.** For an arbitrary real
valuation matrix there is a permutation matrix, itself a feasible point, whose value is at least
the value of every point of the assignment polytope. -/
theorem exists_permMatrix_isMaxOn (v : Matrix n n ℝ) :
    ∃ σ : Equiv.Perm n, σ.permMatrix ℝ ∈ doublyStochastic ℝ n ∧
      IsMaxOn (assignmentValue v) (doublyStochastic ℝ n : Set (Matrix n n ℝ)) (σ.permMatrix ℝ) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image univ (permValue v) univ_nonempty
  refine ⟨σ, permMatrix_mem_doublyStochastic, fun X hX => ?_⟩
  obtain ⟨w, hw0, hw1, hval⟩ := assignmentValue_eq_weighted v hX
  change assignmentValue v X ≤ assignmentValue v (σ.permMatrix ℝ)
  rw [assignmentValue_permMatrix, hval]
  calc ∑ τ, w τ * permValue v τ ≤ ∑ τ, w τ * permValue v σ :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hσ τ (mem_univ τ)) (hw0 τ)
    _ = permValue v σ := by rw [← sum_mul, hw1, one_mul]

/-- **The assignment LP minimum is attained at a permutation matrix** (cost form). -/
theorem exists_permMatrix_isMinOn (v : Matrix n n ℝ) :
    ∃ σ : Equiv.Perm n, σ.permMatrix ℝ ∈ doublyStochastic ℝ n ∧
      IsMinOn (assignmentValue v) (doublyStochastic ℝ n : Set (Matrix n n ℝ)) (σ.permMatrix ℝ) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image univ (permValue v) univ_nonempty
  refine ⟨σ, permMatrix_mem_doublyStochastic, fun X hX => ?_⟩
  obtain ⟨w, hw0, hw1, hval⟩ := assignmentValue_eq_weighted v hX
  change assignmentValue v (σ.permMatrix ℝ) ≤ assignmentValue v X
  rw [assignmentValue_permMatrix, hval]
  calc permValue v σ = ∑ τ, w τ * permValue v σ := by rw [← sum_mul, hw1, one_mul]
    _ ≤ ∑ τ, w τ * permValue v τ :=
        sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hσ τ (mem_univ τ)) (hw0 τ)

/-- **Fractional value bounded by the integral optimum.** If every permutation has value at most
`B`, then so does every point of the assignment polytope. -/
theorem assignmentValue_le_of_forall_permValue_le (v : Matrix n n ℝ) {B : ℝ}
    (hB : ∀ σ : Equiv.Perm n, permValue v σ ≤ B) {X : Matrix n n ℝ}
    (hX : X ∈ doublyStochastic ℝ n) : assignmentValue v X ≤ B := by
  obtain ⟨σ, hσ⟩ := exists_perm_assignmentValue_le v hX
  exact hσ.trans (hB σ)

end MathlibExt.Combinatorics.SquareAssignment
