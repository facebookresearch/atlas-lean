/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.TraceEigenvalues

/-!
# Square assignment: permutation assignments attain the fractional extrema

A *square assignment problem* has a finite set `n` of agents, the same finite set `n` of jobs
(one job per agent, every job filled) and an arbitrary real valuation matrix `v`, where `v i j`
is the value of giving job `j` to agent `i`. Its LP relaxation, the *assignment polytope*, is the
set `doublyStochastic ℝ n` of nonnegative matrices with every row and column sum equal to one,
and the (linear) value of a fractional assignment `X` is `∑ i, ∑ j, v i j * X i j`.

By Birkhoff's theorem (G. Birkhoff, *Tres observaciones sobre el álgebra lineal*,
Rev. Univ. Nac. Tucumán, Ser. A **5** (1946), 147–151), every doubly stochastic matrix is a
convex combination of permutation matrices. The existing theorem
`MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic` gives the cost inequality. Applying it
to negated valuations gives the welfare inequality;
optimizing over the finite set of permutations gives the extrema, without an optimality premise:

* `exists_perm_assignmentValue_le`: some permutation has at least the fractional welfare;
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

/-- The integral assignment gives job `σ i` to agent `i` and has total value `∑ i, v i (σ i)`. -/
def permValue (v : Matrix n n ℝ) (σ : Equiv.Perm n) : ℝ :=
  ∑ i, v i (σ i)

/-- The LP value of a permutation matrix is the value of the corresponding assignment. -/
theorem assignmentValue_permMatrix (v : Matrix n n ℝ) (σ : Equiv.Perm n) :
    assignmentValue v (σ.permMatrix ℝ) = permValue v σ := by
  simp [assignmentValue, permValue, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- For arbitrary real valuations, some permutation is worth at least as much as the given
feasible fractional assignment. -/
theorem exists_perm_assignmentValue_le (v : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ doublyStochastic ℝ n) :
    ∃ σ : Equiv.Perm n, assignmentValue v X ≤ permValue v σ := by
  obtain ⟨σ, hσ⟩ := MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic hX
    (fun i j => -v i j)
  exact ⟨σ, by simpa [assignmentValue, permValue, neg_mul, Finset.sum_neg_distrib] using hσ⟩

/-- **The assignment LP maximum is attained at a permutation matrix.** For an arbitrary real
valuation matrix there is a permutation matrix, itself a feasible point, whose value is at least
the value of every point of the assignment polytope. -/
theorem exists_permMatrix_isMaxOn (v : Matrix n n ℝ) :
    ∃ σ : Equiv.Perm n, σ.permMatrix ℝ ∈ doublyStochastic ℝ n ∧
      IsMaxOn (assignmentValue v) (doublyStochastic ℝ n : Set (Matrix n n ℝ)) (σ.permMatrix ℝ) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image univ (permValue v) univ_nonempty
  refine ⟨σ, permMatrix_mem_doublyStochastic, fun X hX => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_perm_assignmentValue_le v hX
  change assignmentValue v X ≤ assignmentValue v (σ.permMatrix ℝ)
  rw [assignmentValue_permMatrix]
  exact hτ.trans (hσ τ (mem_univ τ))

/-- **The assignment LP minimum is attained at a permutation matrix** (cost form). -/
theorem exists_permMatrix_isMinOn (v : Matrix n n ℝ) :
    ∃ σ : Equiv.Perm n, σ.permMatrix ℝ ∈ doublyStochastic ℝ n ∧
      IsMinOn (assignmentValue v) (doublyStochastic ℝ n : Set (Matrix n n ℝ)) (σ.permMatrix ℝ) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_min_image univ (permValue v) univ_nonempty
  refine ⟨σ, permMatrix_mem_doublyStochastic, fun X hX => ?_⟩
  obtain ⟨τ, hτ⟩ := MetaMathlibExt.exists_perm_sum_le_of_mem_doublyStochastic hX v
  change assignmentValue v (σ.permMatrix ℝ) ≤ assignmentValue v X
  rw [assignmentValue_permMatrix]
  exact (hσ τ (mem_univ τ)).trans hτ

/-- **Fractional value bounded by the integral optimum.** If every permutation has value at most
`B`, then so does every point of the assignment polytope. -/
theorem assignmentValue_le_of_forall_permValue_le (v : Matrix n n ℝ) {B : ℝ}
    (hB : ∀ σ : Equiv.Perm n, permValue v σ ≤ B) {X : Matrix n n ℝ}
    (hX : X ∈ doublyStochastic ℝ n) : assignmentValue v X ≤ B := by
  obtain ⟨σ, hσ⟩ := exists_perm_assignmentValue_le v hX
  exact hσ.trans (hB σ)

end MathlibExt.Combinatorics.SquareAssignment
