/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumOptimal
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Analysis.Convex.LinearProgrammingCertificate
import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# The value of a zero-sum matrix game as a linear program

Let `A : Matrix (Fin m) (Fin n) ℝ` with `m, n ≥ 1` be the payoff matrix of a zero-sum game in the
convention of `MathlibExt.GameTheory.ZeroSumMinimax`: the row player plays `p` and the column
player plays `q`, both points of `Convexity.StdSimplex`, and the row player receives
`p.weights ⬝ᵥ (A *ᵥ q.weights)`, which the row player maximizes and the column player minimizes.
The value `matrixGameValue A` of the game is the maximin value, the left-hand side of
`matrixGame_minimax`.

The row player's linear program maximizes a real `t` of any sign over row strategies `p`
subject to `t ≤ ∑ i, p i * A i j` for every column `j`; the column player's program minimizes a
real `u` of any sign over column strategies `q` subject to `∑ j, A i j * q j ≤ u` for every row
`i`. This file writes the row program in the native form `max {c ⬝ᵥ x | x ≥ 0, B *ᵥ x ≤ b}` of
`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality`, splitting the free
variable as `t = r - s` with `x = (p, r, s) ≥ 0`:

    B = [ -Aᵀ   1  -1 ]     b = [ 0 ]     c = [ 0 ]
        [  1ᵀ   0   0 ]         [ 1 ]         [ 1 ]
        [ -1ᵀ   0   0 ]         [-1 ]         [-1 ]

The `n` column constraints come first and the two rows encoding `∑ i, p i = 1` last, so
`rowLPMatrix A : Matrix (Fin (n + 2)) (Fin (m + 2)) ℝ`. The native dual of this program is the
column player's program: a dual-feasible `y = (q, α, β) ≥ 0` has `q` in the simplex and
`A *ᵥ q ≤ α - β`, and its objective `b ⬝ᵥ y` is `u = α - β`. Neither encoding shifts the payoffs
or assumes that the value has a sign. The split is not injective (adding the same amount to `r`
and `s` changes nothing), so the results below relate feasible points and objectives, not
vectors and strategies one to one. When `0 < m` the feasible set itself is unbounded, since
`r` and `s` can grow together; this ray observation is not a conclusion of
`rowLP_objective_bddAbove`, which bounds only the objective.

## Main results

* `exists_isRowLPOptimal_isColLPOptimal`: both programs have optimal solutions, and both optima
  equal the value of the game.
* `IsRowLPOptimal.exists_isMaximinStrategy`: the weight block of every optimal point of the
  row program is a maximin strategy; `IsColLPOptimal.exists_isMinimaxStrategy` is the column
  analogue.
* `rowObjective_le_colObjective`, `optimal_of_feasible_of_objective_eq`,
  `rowObjective_le_value`, `value_le_colObjective`: weak duality for the two programs; equal
  feasible objectives certify both; every feasible pair brackets the value.
* `matrixGameValue_eq_of_certificate`: a row strategy guaranteeing `t` against every column and
  a column strategy conceding at most `t` to every row certify the value `t` and both
  strategies as optimal.
* `isMaximinStrategy_iff`, `isMinimaxStrategy_iff`: with `m, n ≥ 1`, a strategy is optimal iff
  it guarantees, respectively concedes at most, the value against every pure reply.
* `matrixGameValue_add_const`, `isMaximinStrategy_add_const_iff`,
  `isMinimaxStrategy_add_const_iff`, `isMixedNash_add_const_of_optimal`: adding a constant to
  every entry adds it to the value and changes neither optimal set.
* `matrixGameValue_rockPaperScissors` and `rockPaperScissors_uniform_optimal`:
  rock-paper-scissors has value zero, and the uniform strategy is optimal for both players.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory, Lecture #18: From External Regret to Swap
  Regret and the Minimax Theorem*, Stanford University (November 20, 2013), §3 (the payoff
  convention and the rock-paper-scissors matrix).
* T. Roughgarden, *CS261: A Second Course in Algorithms, Lecture #10: The Minimax Theorem and
  Algorithms for Linear Programming*, Stanford University (February 4, 2016), §1.4 (the row and
  column players' linear programs).
* D. Gale, H. W. Kuhn and A. W. Tucker, *Linear programming and the theory of games*,
  Chapter 19 (starting p. 317), and G. B. Dantzig, *A proof of the equivalence of the
  programming problem and the game problem*, Chapter 20 (starting p. 330), both in
  T. C. Koopmans (ed.), *Activity Analysis of Production and Allocation*, Cowles Commission
  Monograph 13 (1951).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ZeroSumLP

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal

variable {m n : ℕ}

/-- The value of the zero-sum matrix game `A`: the row player's maximin value
`⨆ p, ⨅ q, p.weights ⬝ᵥ (A *ᵥ q.weights)`. Separate facts: this is the left-hand side of
`matrixGame_minimax`, and when `m = 0` or `n = 0` the value is the junk value `0` of an empty
supremum or infimum. -/
noncomputable def matrixGameValue (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ⨆ p : StdSimplex ℝ (Fin m), ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)

/-- The vector `(0, …, 0, 1, -1)` of length `k + 2`. Separate facts: it is the objective `c`
of the row player's linear program (with `k = m`) and its right-hand side `b` (with `k = n`),
and its dot product with a vector `(w, r, s)` is `r - s` (`splitObjective_dotProduct`). -/
noncomputable def splitObjective (k : ℕ) : Fin (k + 2) → ℝ :=
  Fin.append (0 : Fin k → ℝ) ![1, -1]

/-- The split vector `(w, t⁺, t⁻)` of a weight vector `w` and a real `t` of any sign, where
`t⁺ = max t 0` and `t⁻ = max (-t) 0`. Separate fact: `t = t⁺ - t⁻`, so the split vector has
objective `t` (`splitObjective_dotProduct_splitLift`). -/
noncomputable def splitLift {k : ℕ} (w : Fin k → ℝ) (t : ℝ) : Fin (k + 2) → ℝ :=
  Fin.append w ![max t 0, max (-t) 0]

/-- The constraint matrix `B` of the row player's linear program in the native form
`max {c ⬝ᵥ x | x ≥ 0, B *ᵥ x ≤ b}`. Variables `x = (p, r, s)` are indexed by `Fin (m + 2)`:
`p i` at `Fin.castAdd 2 i`, and `r`, `s` at `Fin.natAdd m 0`, `Fin.natAdd m 1`. Constraints are
indexed by `Fin (n + 2)`: for each column `j` the row `-(∑ i, p i * A i j) + r - s ≤ 0`, then
`∑ i, p i ≤ 1` and `-∑ i, p i ≤ -1`. -/
noncomputable def rowLPMatrix (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (n + 2)) (Fin (m + 2)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (-Aᵀ) (Matrix.of fun _ => ![1, -1] : Matrix (Fin n) (Fin 2) ℝ)
      (Matrix.of ![1, -1] : Matrix (Fin 2) (Fin m) ℝ) 0)

/-- `x` is feasible for the row player's linear program: `x ≥ 0` and
`rowLPMatrix A *ᵥ x ≤ splitObjective n` componentwise, in the form of the feasibility hypothesis
of `strong_linear_programming_duality`. -/
def IsRowLPFeasible (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin (m + 2) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j, ((rowLPMatrix A).mulVec x) j ≤ splitObjective n j

/-- `x` is an optimal solution of the row player's linear program: it is feasible, and no
feasible point has a larger objective `splitObjective m ⬝ᵥ x`. -/
def IsRowLPOptimal (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin (m + 2) → ℝ) : Prop :=
  IsRowLPFeasible A x ∧
    ∀ x' : Fin (m + 2) → ℝ, (∀ i, 0 ≤ x' i) →
      (∀ j, ((rowLPMatrix A).mulVec x') j ≤ splitObjective n j) →
        splitObjective m ⬝ᵥ x' ≤ splitObjective m ⬝ᵥ x

/-- `y` is feasible for the native dual of the row player's linear program, which is the column
player's program: `y ≥ 0` and `splitObjective m ≤ (rowLPMatrix A)ᵀ *ᵥ y` componentwise. -/
def IsColLPFeasible (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin (n + 2) → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ ∀ i, splitObjective m i ≤ ((rowLPMatrix A)ᵀ.mulVec y) i

/-- `y` is an optimal solution of the column player's linear program: it is dual feasible, and
no dual-feasible point has a smaller objective `splitObjective n ⬝ᵥ y`. -/
def IsColLPOptimal (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin (n + 2) → ℝ) : Prop :=
  IsColLPFeasible A y ∧
    ∀ y' : Fin (n + 2) → ℝ, (∀ j, 0 ≤ y' j) →
      (∀ i, splitObjective m i ≤ ((rowLPMatrix A)ᵀ.mulVec y') i) →
        splitObjective n ⬝ᵥ y ≤ splitObjective n ⬝ᵥ y'

private theorem forall_fin_add_two {k : ℕ} {P : Fin (k + 2) → Prop}
    (hcast : ∀ j : Fin k, P (Fin.castAdd 2 j))
    (h0 : P (Fin.natAdd k 0)) (h1 : P (Fin.natAdd k 1)) : ∀ j, P j :=
  (Fin.forall_fin_add P).2 ⟨hcast, Fin.forall_fin_two.2 ⟨h0, h1⟩⟩

private theorem splitObjective_castAdd {k : ℕ} (i : Fin k) :
    splitObjective k (Fin.castAdd 2 i) = 0 := by
  simp [splitObjective]

private theorem splitObjective_natAdd_zero {k : ℕ} :
    splitObjective k (Fin.natAdd k 0) = 1 := by
  simp [splitObjective]

private theorem splitObjective_natAdd_one {k : ℕ} :
    splitObjective k (Fin.natAdd k 1) = -1 := by
  simp [splitObjective]

private theorem splitLift_castAdd {k : ℕ} (w : Fin k → ℝ) (t : ℝ) (i : Fin k) :
    splitLift w t (Fin.castAdd 2 i) = w i := by
  simp [splitLift]

private theorem splitLift_natAdd_zero {k : ℕ} (w : Fin k → ℝ) (t : ℝ) :
    splitLift w t (Fin.natAdd k 0) = max t 0 := by
  simp [splitLift]

private theorem splitLift_natAdd_one {k : ℕ} (w : Fin k → ℝ) (t : ℝ) :
    splitLift w t (Fin.natAdd k 1) = max (-t) 0 := by
  simp [splitLift]

private theorem rowLPMatrix_castAdd_castAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (i : Fin m) :
    rowLPMatrix A (Fin.castAdd 2 j) (Fin.castAdd 2 i) = -(A i j) := by
  unfold rowLPMatrix
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
    Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, Matrix.transpose_apply]

private theorem rowLPMatrix_castAdd_natAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) (r : Fin 2) :
    rowLPMatrix A (Fin.castAdd 2 j) (Fin.natAdd m r) = ![1, -1] r := by
  unfold rowLPMatrix
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

private theorem rowLPMatrix_natAdd_zero_castAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) :
    rowLPMatrix A (Fin.natAdd n 0) (Fin.castAdd 2 i) = 1 := by
  unfold rowLPMatrix
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
    Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
  simp

private theorem rowLPMatrix_natAdd_one_castAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) :
    rowLPMatrix A (Fin.natAdd n 1) (Fin.castAdd 2 i) = -1 := by
  unfold rowLPMatrix
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
    Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
  simp

private theorem rowLPMatrix_natAdd_natAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Fin 2) (r : Fin 2) :
    rowLPMatrix A (Fin.natAdd n s) (Fin.natAdd m r) = 0 := by
  unfold rowLPMatrix
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₂]
  simp

private theorem rowLPMatrix_mulVec_castAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin (m + 2) → ℝ) (j : Fin n) :
    ((rowLPMatrix A).mulVec x) (Fin.castAdd 2 j)
      = (x (Fin.natAdd m 0) - x (Fin.natAdd m 1))
        - ∑ i, x (Fin.castAdd 2 i) * A i j := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
  simp only [rowLPMatrix_castAdd_castAdd, rowLPMatrix_castAdd_natAdd]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum : (∑ i, (-(A i j)) * x (Fin.castAdd 2 i))
      = -(∑ i, x (Fin.castAdd 2 i) * A i j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

private theorem rowLPMatrix_mulVec_natAdd_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin (m + 2) → ℝ) :
    ((rowLPMatrix A).mulVec x) (Fin.natAdd n 0) = ∑ i, x (Fin.castAdd 2 i) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
  simp only [rowLPMatrix_natAdd_zero_castAdd, rowLPMatrix_natAdd_natAdd]
  simp

private theorem rowLPMatrix_mulVec_natAdd_one (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin (m + 2) → ℝ) :
    ((rowLPMatrix A).mulVec x) (Fin.natAdd n 1) = -∑ i, x (Fin.castAdd 2 i) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
  simp only [rowLPMatrix_natAdd_one_castAdd, rowLPMatrix_natAdd_natAdd,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem rowLPMatrix_transpose_mulVec_castAdd (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin (n + 2) → ℝ) (i : Fin m) :
    (((rowLPMatrix A)ᵀ).mulVec y) (Fin.castAdd 2 i)
      = (y (Fin.natAdd n 0) - y (Fin.natAdd n 1))
        - ∑ j, A i j * y (Fin.castAdd 2 j) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, rowLPMatrix_castAdd_castAdd,
    rowLPMatrix_natAdd_zero_castAdd, rowLPMatrix_natAdd_one_castAdd]
  have hsum : (∑ j, (-(A i j)) * y (Fin.castAdd 2 j))
      = -(∑ j, A i j * y (Fin.castAdd 2 j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  ring

private theorem rowLPMatrix_transpose_mulVec_natAdd_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin (n + 2) → ℝ) :
    (((rowLPMatrix A)ᵀ).mulVec y) (Fin.natAdd m 0) = ∑ j, y (Fin.castAdd 2 j) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, rowLPMatrix_castAdd_natAdd,
    rowLPMatrix_natAdd_natAdd, Matrix.cons_val_zero]
  simp

private theorem rowLPMatrix_transpose_mulVec_natAdd_one (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin (n + 2) → ℝ) :
    (((rowLPMatrix A)ᵀ).mulVec y) (Fin.natAdd m 1) = -∑ j, y (Fin.castAdd 2 j) := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, rowLPMatrix_castAdd_natAdd,
    rowLPMatrix_natAdd_natAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, add_zero]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem stdSimplex_of_weights {k : ℕ} (w : Fin k → ℝ)
    (hnonneg : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ p : StdSimplex ℝ (Fin k), ∀ i, p.weights i = w i := by
  have hmem : ⇑(Finsupp.equivFunOnFinite.symm w) ∈
      Set.range (fun t : StdSimplex ℝ (Fin k) => ⇑t.weights) := by
    rw [StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro i
      simpa using hnonneg i
    · simpa [Finsupp.sum_fintype] using hsum
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, fun i => ?_⟩
  have hcongr := congrFun hp i
  simpa using hcongr

-- These bounds duplicate the private bounds of `ZeroSumOptimal`; share them when those go public.
private theorem abs_payoff_term_le (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    |p.weights i * A i j * q.weights j| ≤ |A i j| := by
  have hpi : 0 ≤ p.weights i := StdSimplex.weights_nonneg i
  have hpi1 : p.weights i ≤ 1 := StdSimplex.weights_apply_le_one p i
  have hqj : 0 ≤ q.weights j := StdSimplex.weights_nonneg j
  have hqj1 : q.weights j ≤ 1 := StdSimplex.weights_apply_le_one q j
  have hA : 0 ≤ |A i j| := abs_nonneg _
  simp only [abs_mul, abs_of_nonneg hpi, abs_of_nonneg hqj]
  calc p.weights i * |A i j| * q.weights j
      ≤ 1 * |A i j| * q.weights j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi1 hA) hqj
    _ ≤ 1 * |A i j| * 1 := mul_le_mul_of_nonneg_left hqj1 (by positivity)
    _ = |A i j| := by ring

private theorem abs_payoff_le (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) :
    |p.weights ⬝ᵥ (A *ᵥ q.weights)| ≤ ∑ j : Fin n, ∑ i : Fin m, |A i j| := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => abs_payoff_term_le A p q i j

private theorem bddBelow_payoff_left (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) :
    BddBelow (Set.range fun q : StdSimplex ℝ (Fin n) => p.weights ⬝ᵥ (A *ᵥ q.weights)) := by
  refine ⟨-(∑ j : Fin n, ∑ i : Fin m, |A i j|), ?_⟩
  intro b hb
  obtain ⟨q, rfl⟩ := hb
  exact neg_le_of_abs_le (abs_payoff_le A p q)

private theorem bddAbove_payoff_right (A : Matrix (Fin m) (Fin n) ℝ)
    (q : StdSimplex ℝ (Fin n)) :
    BddAbove (Set.range fun p : StdSimplex ℝ (Fin m) => p.weights ⬝ᵥ (A *ᵥ q.weights)) := by
  refine ⟨∑ j : Fin n, ∑ i : Fin m, |A i j|, ?_⟩
  intro b hb
  obtain ⟨p, rfl⟩ := hb
  exact le_of_abs_le (abs_payoff_le A p q)

private theorem bddAbove_maximin_range (A : Matrix (Fin m) (Fin n) ℝ)
    (q₀ : StdSimplex ℝ (Fin n)) :
    BddAbove (Set.range fun p' : StdSimplex ℝ (Fin m) =>
      ⨅ q : StdSimplex ℝ (Fin n), p'.weights ⬝ᵥ (A *ᵥ q.weights)) := by
  refine ⟨∑ j, ∑ i, |A i j|, ?_⟩
  intro b hb
  obtain ⟨p', rfl⟩ := hb
  calc (⨅ q : StdSimplex ℝ (Fin n), p'.weights ⬝ᵥ (A *ᵥ q.weights))
        ≤ p'.weights ⬝ᵥ (A *ᵥ q₀.weights) := ciInf_le (bddBelow_payoff_left A p') q₀
    _ ≤ ∑ j, ∑ i, |A i j| := le_of_abs_le (abs_payoff_le A p' q₀)

private theorem bddBelow_minimax_range (A : Matrix (Fin m) (Fin n) ℝ)
    (p₀ : StdSimplex ℝ (Fin m)) :
    BddBelow (Set.range fun q' : StdSimplex ℝ (Fin n) =>
      ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q'.weights)) := by
  refine ⟨-(∑ j, ∑ i, |A i j|), ?_⟩
  intro b hb
  obtain ⟨q', rfl⟩ := hb
  calc -(∑ j, ∑ i, |A i j|) ≤ p₀.weights ⬝ᵥ (A *ᵥ q'.weights) :=
          neg_le_of_abs_le (abs_payoff_le A p₀ q')
    _ ≤ ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q'.weights) :=
          le_ciSup (bddAbove_payoff_right A q') p₀

private theorem vecMul_le_abs_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (j : Fin n) :
    (p.weights ᵥ* A) j ≤ ∑ i, |A i j| := by
  rw [Matrix.vecMul_apply_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  have hpi : 0 ≤ p.weights i := StdSimplex.weights_nonneg i
  have hpi1 : p.weights i ≤ 1 := StdSimplex.weights_apply_le_one p i
  calc p.weights i * A i j ≤ p.weights i * |A i j| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpi
    _ ≤ 1 * |A i j| := mul_le_mul_of_nonneg_right hpi1 (abs_nonneg _)
    _ = |A i j| := one_mul _

private theorem neg_abs_sum_le_vecMul (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (j : Fin n) :
    -(∑ j', ∑ i, |A i j'|) ≤ (p.weights ᵥ* A) j := by
  have h1 : (∑ i, -|A i j|) ≤ (p.weights ᵥ* A) j := by
    rw [Matrix.vecMul_apply_eq_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpi : 0 ≤ p.weights i := StdSimplex.weights_nonneg i
    have hpi1 : p.weights i ≤ 1 := StdSimplex.weights_apply_le_one p i
    have hA : -|A i j| ≤ A i j := neg_abs_le _
    have hmul := mul_le_mul_of_nonneg_left hA hpi
    have hle : p.weights i * |A i j| ≤ |A i j| := by
      calc p.weights i * |A i j| ≤ 1 * |A i j| :=
              mul_le_mul_of_nonneg_right hpi1 (abs_nonneg _)
        _ = |A i j| := one_mul _
    have heq : p.weights i * (-|A i j|) = -(p.weights i * |A i j|) := by ring
    linarith
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (∑ i, |A i j|) ≤ ∑ j', ∑ i, |A i j'| :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j' => ∑ i, |A i j'|)
      (fun j' _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j)
  linarith

private theorem le_payoff_of_le_vecMul (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) (t : ℝ)
    (h : ∀ j, t ≤ (p.weights ᵥ* A) j) :
    t ≤ p.weights ⬝ᵥ (A *ᵥ q.weights) := by
  have hexpand : p.weights ⬝ᵥ (A *ᵥ q.weights)
      = ∑ j, (p.weights ᵥ* A) j * q.weights j := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
  rw [hexpand]
  have hsum : (∑ j, t * q.weights j) = t := by
    rw [← Finset.mul_sum, q.total_of_fintype, mul_one]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (h j) (StdSimplex.weights_nonneg j)

private theorem payoff_le_of_mulVec_le (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) (u : ℝ)
    (h : ∀ i, (A *ᵥ q.weights) i ≤ u) :
    p.weights ⬝ᵥ (A *ᵥ q.weights) ≤ u := by
  have hexpand : p.weights ⬝ᵥ (A *ᵥ q.weights)
      = ∑ i, p.weights i * (A *ᵥ q.weights) i := rfl
  rw [hexpand]
  have hsum : (∑ i, p.weights i * u) = u := by
    rw [← Finset.sum_mul, p.total_of_fintype, one_mul]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h i) (StdSimplex.weights_nonneg i)

/-- The objective of a split vector `x = (w, r, s)` is `r - s`. -/
theorem splitObjective_dotProduct {k : ℕ} (x : Fin (k + 2) → ℝ) :
    splitObjective k ⬝ᵥ x = x (Fin.natAdd k 0) - x (Fin.natAdd k 1) := by
  unfold splitObjective dotProduct
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_two]
  simp
  ring

/-- The split vector of `w` and `t` has objective `t`. -/
theorem splitObjective_dotProduct_splitLift {k : ℕ} (w : Fin k → ℝ) (t : ℝ) :
    splitObjective k ⬝ᵥ splitLift w t = t := by
  rw [splitObjective_dotProduct]
  unfold splitLift
  rw [Fin.append_right, Fin.append_right]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact max_zero_sub_max_neg_zero_eq_self t

/-- **Row program, from the game.** A row strategy `p` and a real `t` of any sign with
`t ≤ ∑ i, p i * A i j` for every column `j` give the feasible point `(p, t⁺, t⁻)` of the row
player's linear program. This lemma proves feasibility. The objective equality is proved
separately by `splitObjective_dotProduct_splitLift`. -/
theorem isRowLPFeasible_splitLift (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    {t : ℝ} (ht : ∀ j, t ≤ (p.weights ᵥ* A) j) :
    IsRowLPFeasible A (splitLift p.weights t) := by
  constructor
  · apply forall_fin_add_two
    · intro i
      rw [splitLift_castAdd]
      exact StdSimplex.weights_nonneg i
    · rw [splitLift_natAdd_zero]
      exact le_max_right t 0
    · rw [splitLift_natAdd_one]
      exact le_max_right (-t) 0
  · apply forall_fin_add_two
    · intro j
      rw [rowLPMatrix_mulVec_castAdd, splitObjective_castAdd]
      simp only [splitLift_natAdd_zero, splitLift_natAdd_one, splitLift_castAdd,
        max_zero_sub_max_neg_zero_eq_self]
      have hj := ht j
      rw [Matrix.vecMul_apply_eq_sum] at hj
      linarith
    · rw [rowLPMatrix_mulVec_natAdd_zero, splitObjective_natAdd_zero]
      simp only [splitLift_castAdd]
      have h := p.total_of_fintype
      linarith
    · rw [rowLPMatrix_mulVec_natAdd_one, splitObjective_natAdd_one]
      simp only [splitLift_castAdd]
      have h := p.total_of_fintype
      linarith

/-- **Row program, to the game.** The weight block of a feasible point `x = (p, r, s)` of the row
player's linear program is a row strategy `p`, and the objective `r - s` of `x` is at most
`∑ i, p i * A i j` for every column `j`. -/
theorem IsRowLPFeasible.exists_stdSimplex {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin (m + 2) → ℝ} (hx : IsRowLPFeasible A x) :
    ∃ p : StdSimplex ℝ (Fin m), (∀ i, p.weights i = x (Fin.castAdd 2 i)) ∧
      ∀ j, splitObjective m ⬝ᵥ x ≤ (p.weights ᵥ* A) j := by
  obtain ⟨hxnonneg, hxle⟩ := hx
  have h0 := hxle (Fin.natAdd n 0)
  have h1 := hxle (Fin.natAdd n 1)
  rw [rowLPMatrix_mulVec_natAdd_zero, splitObjective_natAdd_zero] at h0
  rw [rowLPMatrix_mulVec_natAdd_one, splitObjective_natAdd_one] at h1
  have hsum : (∑ i, x (Fin.castAdd 2 i)) = 1 := by linarith
  obtain ⟨p, hp⟩ := stdSimplex_of_weights (fun i => x (Fin.castAdd 2 i))
    (fun i => hxnonneg (Fin.castAdd 2 i)) hsum
  refine ⟨p, hp, ?_⟩
  intro j
  have hj := hxle (Fin.castAdd 2 j)
  rw [rowLPMatrix_mulVec_castAdd, splitObjective_castAdd] at hj
  rw [splitObjective_dotProduct]
  have hvec : (p.weights ᵥ* A) j = ∑ i, x (Fin.castAdd 2 i) * A i j := by
    rw [Matrix.vecMul_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp i]
  rw [hvec]
  linarith

/-- **Column program, from the game.** A column strategy `q` and a real `u` of any sign with
`∑ j, A i j * q j ≤ u` for every row `i` give the dual-feasible point `(q, u⁺, u⁻)`. This
lemma proves feasibility. The objective equality is proved separately by
`splitObjective_dotProduct_splitLift`. -/
theorem isColLPFeasible_splitLift (A : Matrix (Fin m) (Fin n) ℝ) (q : StdSimplex ℝ (Fin n))
    {u : ℝ} (hu : ∀ i, (A *ᵥ q.weights) i ≤ u) :
    IsColLPFeasible A (splitLift q.weights u) := by
  constructor
  · apply forall_fin_add_two
    · intro j
      rw [splitLift_castAdd]
      exact StdSimplex.weights_nonneg j
    · rw [splitLift_natAdd_zero]
      exact le_max_right u 0
    · rw [splitLift_natAdd_one]
      exact le_max_right (-u) 0
  · apply forall_fin_add_two
    · intro i
      rw [rowLPMatrix_transpose_mulVec_castAdd, splitObjective_castAdd]
      simp only [splitLift_natAdd_zero, splitLift_natAdd_one, splitLift_castAdd,
        max_zero_sub_max_neg_zero_eq_self]
      have hi := hu i
      rw [Matrix.mulVec_apply_eq_sum] at hi
      linarith
    · rw [rowLPMatrix_transpose_mulVec_natAdd_zero, splitObjective_natAdd_zero]
      simp only [splitLift_castAdd]
      have h := q.total_of_fintype
      linarith
    · rw [rowLPMatrix_transpose_mulVec_natAdd_one, splitObjective_natAdd_one]
      simp only [splitLift_castAdd]
      have h := q.total_of_fintype
      linarith

/-- **Column program, to the game.** The weight block of a dual-feasible point
`y = (q, α, β)` is a column strategy `q`, and `∑ j, A i j * q j` is at most the objective
`α - β` of `y` for every row `i`. -/
theorem IsColLPFeasible.exists_stdSimplex {A : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin (n + 2) → ℝ} (hy : IsColLPFeasible A y) :
    ∃ q : StdSimplex ℝ (Fin n), (∀ j, q.weights j = y (Fin.castAdd 2 j)) ∧
      ∀ i, (A *ᵥ q.weights) i ≤ splitObjective n ⬝ᵥ y := by
  obtain ⟨hynonneg, hyle⟩ := hy
  have h0 := hyle (Fin.natAdd m 0)
  have h1 := hyle (Fin.natAdd m 1)
  rw [splitObjective_natAdd_zero, rowLPMatrix_transpose_mulVec_natAdd_zero] at h0
  rw [splitObjective_natAdd_one, rowLPMatrix_transpose_mulVec_natAdd_one] at h1
  have hsum : (∑ j, y (Fin.castAdd 2 j)) = 1 := by linarith
  obtain ⟨q, hq⟩ := stdSimplex_of_weights (fun j => y (Fin.castAdd 2 j))
    (fun j => hynonneg (Fin.castAdd 2 j)) hsum
  refine ⟨q, hq, ?_⟩
  intro i
  have hi := hyle (Fin.castAdd 2 i)
  rw [splitObjective_castAdd, rowLPMatrix_transpose_mulVec_castAdd] at hi
  rw [splitObjective_dotProduct]
  have hvec : (A *ᵥ q.weights) i = ∑ j, A i j * y (Fin.castAdd 2 j) := by
    rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hq j]
  rw [hvec]
  linarith

/-- With at least one row, the row player's linear program is feasible. This is the
feasibility hypothesis of `strong_linear_programming_duality` for `rowLPMatrix A`. -/
theorem rowLP_feasible (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x : Fin (m + 2) → ℝ, (∀ i, 0 ≤ x i) ∧
      ∀ j, ((rowLPMatrix A).mulVec x) j ≤ splitObjective n j := by
  have hfeas := isRowLPFeasible_splitLift A (StdSimplex.single ⟨0, hm⟩)
    (t := -(∑ j, ∑ i, |A i j|))
    (fun j => neg_abs_sum_le_vecMul A (StdSimplex.single ⟨0, hm⟩) j)
  obtain ⟨hx1, hx2⟩ := hfeas
  exact ⟨_, hx1, hx2⟩

/-- With at least one column, the objective of the row player's linear program is bounded above
on its feasible set. This is the boundedness hypothesis of `strong_linear_programming_duality`
for `rowLPMatrix A`. -/
theorem rowLP_objective_bddAbove (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ M : ℝ, ∀ x : Fin (m + 2) → ℝ, (∀ i, 0 ≤ x i) →
      (∀ j, ((rowLPMatrix A).mulVec x) j ≤ splitObjective n j) →
        splitObjective m ⬝ᵥ x ≤ M := by
  refine ⟨∑ j, ∑ i, |A i j|, ?_⟩
  intro x hxnonneg hxle
  obtain ⟨p, hp, hobj⟩ := IsRowLPFeasible.exists_stdSimplex ⟨hxnonneg, hxle⟩
  have h1 := hobj ⟨0, hn⟩
  have h2 := vecMul_le_abs_sum A p ⟨0, hn⟩
  have h3 : (∑ i, |A i ⟨0, hn⟩|) ≤ ∑ j, ∑ i, |A i j| :=
    Finset.single_le_sum (s := Finset.univ) (f := fun j => ∑ i, |A i j|)
      (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ _)
  linarith

/-- **The value of a zero-sum game is the common optimum of the two linear programs.** For a
real matrix game with at least one row and one column, the row player's linear program and its
native dual, the column player's program, both have optimal solutions, and both optimal
objectives equal the value `matrixGameValue A`. -/
theorem exists_isRowLPOptimal_isColLPOptimal (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (x : Fin (m + 2) → ℝ) (y : Fin (n + 2) → ℝ), IsRowLPOptimal A x ∧ IsColLPOptimal A y ∧
      splitObjective m ⬝ᵥ x = matrixGameValue A ∧
        splitObjective n ⬝ᵥ y = matrixGameValue A := by
  obtain ⟨x, y, hx, hAx, hy, hAty, heq⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality
      (rowLPMatrix A) (splitObjective n) (splitObjective m)
      (rowLP_feasible hm A) (rowLP_objective_bddAbove hn A)
  obtain ⟨hoptx, hopty⟩ :=
    MathlibExt.Analysis.Convex.LPCertificate.feasible_pair_equal_objectives_optimal
      (rowLPMatrix A) (splitObjective n) (splitObjective m) hx hAx hy hAty heq
  have hxopt : IsRowLPOptimal A x := ⟨⟨hx, hAx⟩, hoptx⟩
  have hyopt : IsColLPOptimal A y := ⟨⟨hy, hAty⟩, hopty⟩
  obtain ⟨p, hp, hobj⟩ := IsRowLPFeasible.exists_stdSimplex ⟨hx, hAx⟩
  obtain ⟨q, hq, hobj'⟩ := IsColLPFeasible.exists_stdSimplex ⟨hy, hAty⟩
  have hinf : splitObjective m ⬝ᵥ x
      ≤ ⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact le_ciInf (fun q' => le_payoff_of_le_vecMul A p q' _ hobj)
  have hval_le : splitObjective m ⬝ᵥ x ≤ matrixGameValue A :=
    le_ciSup_of_le (bddAbove_maximin_range A (StdSimplex.single ⟨0, hn⟩)) p hinf
  have hsup : (⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights))
      ≤ splitObjective n ⬝ᵥ y := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact ciSup_le (fun p' => payoff_le_of_mulVec_le A p' q _ hobj')
  have hminimax : matrixGameValue A
      = ⨅ q' : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m),
        p.weights ⬝ᵥ (A *ᵥ q'.weights) :=
    matrixGame_minimax hm hn A
  have hval_ge : matrixGameValue A ≤ splitObjective n ⬝ᵥ y := by
    rw [hminimax]
    exact ciInf_le_of_le
      (bddBelow_minimax_range A (StdSimplex.single ⟨0, hm⟩)) q hsup
  have hxeq : splitObjective m ⬝ᵥ x = matrixGameValue A := by
    apply le_antisymm hval_le
    rw [heq]
    exact hval_ge
  have hyeq : splitObjective n ⬝ᵥ y = matrixGameValue A := by
    apply le_antisymm _ hval_ge
    rw [← heq]
    exact hval_le
  exact ⟨x, y, hxopt, hyopt, hxeq, hyeq⟩

/-- Optimality in the row player's linear program implies `0 < m` and `0 < n`: a feasible
point has a strategy in `StdSimplex ℝ (Fin m)`, and with `n = 0` every level would be
feasible. -/
theorem IsRowLPOptimal.pos {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin (m + 2) → ℝ} (hx : IsRowLPOptimal A x) : 0 < m ∧ 0 < n := by
  obtain ⟨p, _, _⟩ := IsRowLPFeasible.exists_stdSimplex hx.1
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr (StdSimplex.nonempty p)
  refine ⟨hm, ?_⟩
  by_contra hn0
  push Not at hn0
  have hn_eq : n = 0 := Nat.le_zero.mp hn0
  subst hn_eq
  have hfeas := isRowLPFeasible_splitLift A p
    (t := splitObjective m ⬝ᵥ x + 1) (fun j => Fin.elim0 j)
  have hle := hx.2 _ hfeas.1 hfeas.2
  rw [splitObjective_dotProduct_splitLift] at hle
  linarith

/-- Optimality in the column player's linear program implies `0 < m` and `0 < n`: a feasible
point has a strategy in `StdSimplex ℝ (Fin n)`, and with `m = 0` every level would be
feasible. -/
theorem IsColLPOptimal.pos {A : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin (n + 2) → ℝ} (hy : IsColLPOptimal A y) : 0 < m ∧ 0 < n := by
  obtain ⟨q, _, _⟩ := IsColLPFeasible.exists_stdSimplex hy.1
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr (StdSimplex.nonempty q)
  refine ⟨?_, hn⟩
  by_contra hm0
  push Not at hm0
  have hm_eq : m = 0 := Nat.le_zero.mp hm0
  subst hm_eq
  have hfeas := isColLPFeasible_splitLift A q
    (u := splitObjective n ⬝ᵥ y - 1) (fun i => Fin.elim0 i)
  have hle := hy.2 _ hfeas.1 hfeas.2
  rw [splitObjective_dotProduct_splitLift] at hle
  linarith

/-- Every optimal solution of the row player's linear program has objective equal to the value of
the game. -/
theorem IsRowLPOptimal.objective_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin (m + 2) → ℝ} (hx : IsRowLPOptimal A x) :
    splitObjective m ⬝ᵥ x = matrixGameValue A := by
  obtain ⟨hm, hn⟩ := hx.pos
  obtain ⟨x₀, y₀, hx₀, hy₀, hx₀eq, hy₀eq⟩ :=
    exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨hxfeas, hxopt⟩ := hx
  obtain ⟨hx₀feas, hx₀opt⟩ := hx₀
  have h1 : splitObjective m ⬝ᵥ x₀ ≤ splitObjective m ⬝ᵥ x :=
    hxopt x₀ hx₀feas.1 hx₀feas.2
  have h2 : splitObjective m ⬝ᵥ x ≤ splitObjective m ⬝ᵥ x₀ :=
    hx₀opt x hxfeas.1 hxfeas.2
  rw [hx₀eq] at h1 h2
  exact le_antisymm h2 h1

/-- Every optimal solution of the column player's linear program has objective equal to the
value of the game. -/
theorem IsColLPOptimal.objective_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin (n + 2) → ℝ} (hy : IsColLPOptimal A y) :
    splitObjective n ⬝ᵥ y = matrixGameValue A := by
  obtain ⟨hm, hn⟩ := hy.pos
  obtain ⟨x₀, y₀, hx₀, hy₀, hx₀eq, hy₀eq⟩ :=
    exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨hyfeas, hyopt⟩ := hy
  obtain ⟨hy₀feas, hy₀opt⟩ := hy₀
  have h1 : splitObjective n ⬝ᵥ y ≤ splitObjective n ⬝ᵥ y₀ :=
    hyopt y₀ hy₀feas.1 hy₀feas.2
  have h2 : splitObjective n ⬝ᵥ y₀ ≤ splitObjective n ⬝ᵥ y :=
    hy₀opt y hyfeas.1 hyfeas.2
  rw [hy₀eq] at h1 h2
  exact le_antisymm h1 h2

/-- **The weight block of every optimal point of the row player's linear program is a maximin
strategy** (the whole augmented vector is not). The weight block of an optimal point
`x = (p, r, s)` is a row strategy `p` with `IsMaximinStrategy A p`. -/
theorem IsRowLPOptimal.exists_isMaximinStrategy
    {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin (m + 2) → ℝ} (hx : IsRowLPOptimal A x) :
    ∃ p : StdSimplex ℝ (Fin m), (∀ i, p.weights i = x (Fin.castAdd 2 i)) ∧
      IsMaximinStrategy A p := by
  obtain ⟨_, hn⟩ := hx.pos
  obtain ⟨p, hp, hobj⟩ := IsRowLPFeasible.exists_stdSimplex hx.1
  have hxeq : splitObjective m ⬝ᵥ x = matrixGameValue A :=
    IsRowLPOptimal.objective_eq hx
  have heq : (⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights))
      = matrixGameValue A := by
    apply le_antisymm
    · exact le_ciSup_of_le (bddAbove_maximin_range A (StdSimplex.single ⟨0, hn⟩)) p
        le_rfl
    · rw [← hxeq]
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact le_ciInf (fun q' => le_payoff_of_le_vecMul A p q' _ hobj)
  refine ⟨p, hp, ?_⟩
  exact heq

/-- **The weight block of every optimal point of the column player's linear program is a minimax
strategy** (the whole augmented vector is not). The weight block of an optimal point
`y = (q, α, β)` is a column strategy `q` with `IsMinimaxStrategy A q`. -/
theorem IsColLPOptimal.exists_isMinimaxStrategy
    {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin (n + 2) → ℝ} (hy : IsColLPOptimal A y) :
    ∃ q : StdSimplex ℝ (Fin n), (∀ j, q.weights j = y (Fin.castAdd 2 j)) ∧
      IsMinimaxStrategy A q := by
  obtain ⟨hm, hn⟩ := hy.pos
  obtain ⟨q, hq, hobj'⟩ := IsColLPFeasible.exists_stdSimplex hy.1
  have hyeq : splitObjective n ⬝ᵥ y = matrixGameValue A :=
    IsColLPOptimal.objective_eq hy
  have heq : (⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights))
      = ⨅ q' : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m),
        p.weights ⬝ᵥ (A *ᵥ q'.weights) := by
    apply le_antisymm
    · have hsup : (⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights))
          ≤ splitObjective n ⬝ᵥ y := by
        have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        exact ciSup_le (fun p' => payoff_le_of_mulVec_le A p' q _ hobj')
      have hminimax : matrixGameValue A
          = ⨅ q' : StdSimplex ℝ (Fin n), ⨆ p : StdSimplex ℝ (Fin m),
            p.weights ⬝ᵥ (A *ᵥ q'.weights) :=
        matrixGame_minimax hm hn A
      rw [hyeq, hminimax] at hsup
      exact hsup
    · exact ciInf_le_of_le (bddBelow_minimax_range A (StdSimplex.single ⟨0, hm⟩)) q
        le_rfl
  refine ⟨q, hq, ?_⟩
  exact heq

/-! ### Certificates, optimal strategies and constant shifts -/

/-- **Weak duality for the two programs.** Every row-feasible objective is at most every
column-feasible objective. -/
theorem rowObjective_le_colObjective {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin (m + 2) → ℝ}
    {y : Fin (n + 2) → ℝ} (hx : IsRowLPFeasible A x) (hy : IsColLPFeasible A y) :
    splitObjective m ⬝ᵥ x ≤ splitObjective n ⬝ᵥ y :=
  MathlibExt.Analysis.Convex.LPWeakDuality.weak_linear_programming_duality
    (rowLPMatrix A) (splitObjective n) (splitObjective m) hx.1 hx.2 hy.1 hy.2

/-- **Equal feasible objectives certify both programs.** A row-feasible and a column-feasible
point with equal objectives are optimal for their programs. -/
theorem optimal_of_feasible_of_objective_eq {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin (m + 2) → ℝ} {y : Fin (n + 2) → ℝ} (hx : IsRowLPFeasible A x)
    (hy : IsColLPFeasible A y) (h : splitObjective m ⬝ᵥ x = splitObjective n ⬝ᵥ y) :
    IsRowLPOptimal A x ∧ IsColLPOptimal A y := by
  obtain ⟨h₁, h₂⟩ :=
    MathlibExt.Analysis.Convex.LPCertificate.feasible_pair_equal_objectives_optimal
      (rowLPMatrix A) (splitObjective n) (splitObjective m) hx.1 hx.2 hy.1 hy.2 h
  exact ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩⟩

/-- With at least one row and one column, every row-feasible objective is at most the value. -/
theorem rowObjective_le_value (hm : 0 < m) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin (m + 2) → ℝ} (hx : IsRowLPFeasible A x) :
    splitObjective m ⬝ᵥ x ≤ matrixGameValue A := by
  obtain ⟨-, y, -, hy, -, hyv⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  exact hyv ▸ rowObjective_le_colObjective hx hy.1

/-- With at least one row and one column, the value is at most every column-feasible
objective. -/
theorem value_le_colObjective (hm : 0 < m) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin (n + 2) → ℝ} (hy : IsColLPFeasible A y) :
    matrixGameValue A ≤ splitObjective n ⬝ᵥ y := by
  obtain ⟨x, -, hx, -, hxv, -⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  exact hxv ▸ rowObjective_le_colObjective hx.1 hy

/-- **Game-level certificate.** If the row strategy `p` guarantees at least `t` against every
column and the column strategy `q` concedes at most `t` to every row, then `t` is the value of
the game, `p` is a maximin strategy and `q` is a minimax strategy. -/
theorem matrixGameValue_eq_of_certificate {A : Matrix (Fin m) (Fin n) ℝ}
    (p : StdSimplex ℝ (Fin m)) (q : StdSimplex ℝ (Fin n)) {t : ℝ}
    (hp : ∀ j, t ≤ (p.weights ᵥ* A) j) (hq : ∀ i, (A *ᵥ q.weights) i ≤ t) :
    matrixGameValue A = t ∧ IsMaximinStrategy A p ∧ IsMinimaxStrategy A q := by
  obtain ⟨hxo, hyo⟩ := optimal_of_feasible_of_objective_eq (isRowLPFeasible_splitLift A p hp)
    (isColLPFeasible_splitLift A q hq)
    (by rw [splitObjective_dotProduct_splitLift, splitObjective_dotProduct_splitLift])
  have hv := hxo.objective_eq
  rw [splitObjective_dotProduct_splitLift] at hv
  obtain ⟨p', hp', hmax⟩ := hxo.exists_isMaximinStrategy
  obtain ⟨q', hq', hmin⟩ := hyo.exists_isMinimaxStrategy
  have ep : p' = p := StdSimplex.ext (Finsupp.ext fun i => by rw [hp' i, splitLift_castAdd])
  have eq : q' = q := StdSimplex.ext (Finsupp.ext fun j => by rw [hq' j, splitLift_castAdd])
  exact ⟨hv.symm, ep ▸ hmax, eq ▸ hmin⟩

/-- Helper: the payoff of `p` against the pure column `j` is `(pᵀA)ⱼ`. -/
private theorem payoff_single_right (A : Matrix (Fin m) (Fin n) ℝ) (p : StdSimplex ℝ (Fin m))
    (j : Fin n) : p.weights ⬝ᵥ (A *ᵥ (StdSimplex.single j).weights) = (p.weights ᵥ* A) j := by
  rw [Matrix.dotProduct_mulVec]
  simp [dotProduct, StdSimplex.weights_single, Finsupp.single_apply]

/-- Helper: the payoff of the pure row `i` against `q` is `(Aq)ᵢ`. -/
private theorem payoff_single_left (A : Matrix (Fin m) (Fin n) ℝ) (q : StdSimplex ℝ (Fin n))
    (i : Fin m) : (StdSimplex.single i).weights ⬝ᵥ (A *ᵥ q.weights) = (A *ᵥ q.weights) i := by
  simp [dotProduct, StdSimplex.weights_single, Finsupp.single_apply]

/-- **Maximin strategies are those guaranteeing the value.** With at least one row and one
column, `p` is a maximin strategy iff `matrixGameValue A ≤ (pᵀA)ⱼ` for every column `j`. -/
theorem isMaximinStrategy_iff (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (p : StdSimplex ℝ (Fin m)) :
    IsMaximinStrategy A p ↔ ∀ j, matrixGameValue A ≤ (p.weights ᵥ* A) j := by
  constructor
  · intro h j
    have hle : (⨅ q : StdSimplex ℝ (Fin n), p.weights ⬝ᵥ (A *ᵥ q.weights)) ≤
        p.weights ⬝ᵥ (A *ᵥ (StdSimplex.single j).weights) :=
      ciInf_le (bddBelow_payoff_left A p) _
    rw [h, payoff_single_right] at hle
    exact hle
  · intro h
    obtain ⟨-, y, -, hy, -, hyv⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
    obtain ⟨q, -, hq⟩ := hy.1.exists_stdSimplex
    rw [hyv] at hq
    exact (matrixGameValue_eq_of_certificate p q h hq).2.1

/-- **Minimax strategies are those conceding at most the value.** With at least one row and one
column, `q` is a minimax strategy iff `(Aq)ᵢ ≤ matrixGameValue A` for every row `i`. -/
theorem isMinimaxStrategy_iff (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (q : StdSimplex ℝ (Fin n)) :
    IsMinimaxStrategy A q ↔ ∀ i, (A *ᵥ q.weights) i ≤ matrixGameValue A := by
  constructor
  · intro h i
    have hle : (StdSimplex.single i).weights ⬝ᵥ (A *ᵥ q.weights) ≤
        ⨆ p : StdSimplex ℝ (Fin m), p.weights ⬝ᵥ (A *ᵥ q.weights) :=
      le_ciSup (bddAbove_payoff_right A q) _
    rw [IsMinimaxStrategy, ← matrixGame_minimax hm hn A] at h
    rw [h, payoff_single_left] at hle
    exact hle
  · intro h
    obtain ⟨x, -, hx, -, hxv, -⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
    obtain ⟨p, -, hp⟩ := hx.1.exists_stdSimplex
    rw [hxv] at hp
    exact (matrixGameValue_eq_of_certificate p q hp h).2.2

/-- Adding `c` to every entry adds `c` to every column payoff `(pᵀA)ⱼ` of a row strategy. -/
theorem weights_vecMul_add_const (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (p : StdSimplex ℝ (Fin m)) (j : Fin n) :
    (p.weights ᵥ* (A + Matrix.of fun _ _ => c)) j = (p.weights ᵥ* A) j + c := by
  rw [Matrix.vecMul_add, Pi.add_apply]
  congr 1
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  rw [← Finset.sum_mul, p.total_of_fintype, one_mul]

/-- Adding `c` to every entry adds `c` to every row payoff `(Aq)ᵢ` against a column strategy. -/
theorem add_const_mulVec_weights (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (q : StdSimplex ℝ (Fin n)) (i : Fin m) :
    ((A + Matrix.of fun _ _ => c) *ᵥ q.weights) i = (A *ᵥ q.weights) i + c := by
  rw [Matrix.add_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Finset.mul_sum, q.total_of_fintype, mul_one]

/-- **Shift invariance of the value.** For a real `m × n` matrix with `m, n ≥ 1` and a real `c`,
adding `c` to every entry adds `c` to the value. -/
theorem matrixGameValue_add_const (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) : matrixGameValue (A + Matrix.of fun _ _ => c) = matrixGameValue A + c := by
  obtain ⟨x, y, hx, hy, hxv, hyv⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨p, -, hp⟩ := hx.1.exists_stdSimplex
  obtain ⟨q, -, hq⟩ := hy.1.exists_stdSimplex
  rw [hxv] at hp
  rw [hyv] at hq
  exact (matrixGameValue_eq_of_certificate p q
    (fun j => by rw [weights_vecMul_add_const]; linarith [hp j])
    (fun i => by rw [add_const_mulVec_weights]; linarith [hq i])).1

/-- **Shift invariance of the maximin strategies.** With `m, n ≥ 1`, adding a constant to every
entry does not change which row strategies are maximin. -/
theorem isMaximinStrategy_add_const_iff (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (p : StdSimplex ℝ (Fin m)) :
    IsMaximinStrategy (A + Matrix.of fun _ _ => c) p ↔ IsMaximinStrategy A p := by
  rw [isMaximinStrategy_iff hm hn, isMaximinStrategy_iff hm hn, matrixGameValue_add_const hm hn]
  simp only [weights_vecMul_add_const, add_le_add_iff_right]

/-- **Shift invariance of the minimax strategies.** With `m, n ≥ 1`, adding a constant to every
entry does not change which column strategies are minimax. -/
theorem isMinimaxStrategy_add_const_iff (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (q : StdSimplex ℝ (Fin n)) :
    IsMinimaxStrategy (A + Matrix.of fun _ _ => c) q ↔ IsMinimaxStrategy A q := by
  rw [isMinimaxStrategy_iff hm hn, isMinimaxStrategy_iff hm hn, matrixGameValue_add_const hm hn]
  simp only [add_const_mulVec_weights, add_le_add_iff_right]

/-- An optimal pair of `A` is a mixed Nash equilibrium of the zero-sum game `A` and of the
shifted game `A + c`, for every real `c`. -/
theorem isMixedNash_add_const_of_optimal (hm : 0 < m) (hn : 0 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {p : StdSimplex ℝ (Fin m)} {q : StdSimplex ℝ (Fin n)}
    (hp : IsMaximinStrategy A p) (hq : IsMinimaxStrategy A q) (c : ℝ) :
    MixedNashExistence.IsMixedNash (zeroSumPayoffs A) (zeroSumProfile p q) ∧
      MixedNashExistence.IsMixedNash (zeroSumPayoffs (A + Matrix.of fun _ _ => c))
        (zeroSumProfile p q) :=
  ⟨matrixGame_isMixedNash_of_optimal hm hn hp hq,
    matrixGame_isMixedNash_of_optimal hm hn ((isMaximinStrategy_add_const_iff hm hn A c p).2 hp)
      ((isMinimaxStrategy_add_const_iff hm hn A c q).2 hq)⟩

/-- The payoff matrix of rock-paper-scissors for the row player, with the actions ordered rock,
paper, scissors: a win pays `1`, a loss `-1` and a tie `0`. -/
noncomputable def rockPaperScissors : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, 1; 1, 0, -1; -1, 1, 0]

private theorem rpsUniform_exists :
    ∃ u : StdSimplex ℝ (Fin 3), ∀ i, u.weights i = 1 / 3 := by
  have hsum : (∑ _ : Fin 3, (1 / 3 : ℝ)) = 1 := by norm_num [Fin.sum_univ_three]
  exact stdSimplex_of_weights (fun _ => 1 / 3)
    (fun _ => show (0 : ℝ) ≤ 1 / 3 by norm_num) hsum

private theorem rps_uniform_mulVec (u : StdSimplex ℝ (Fin 3))
    (hu : ∀ i, u.weights i = 1 / 3) (i : Fin 3) :
    (rockPaperScissors *ᵥ u.weights) i = 0 := by
  fin_cases i
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]
  · norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]

private theorem rps_uniform_vecMul (u : StdSimplex ℝ (Fin 3))
    (hu : ∀ i, u.weights i = 1 / 3) (j : Fin 3) :
    (u.weights ᵥ* rockPaperScissors) j = 0 := by
  fin_cases j
  · norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]
  · norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]
  · norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, hu, rockPaperScissors]

private theorem rps_payoff_right (u : StdSimplex ℝ (Fin 3))
    (hu : ∀ i, u.weights i = 1 / 3) (p : StdSimplex ℝ (Fin 3)) :
    p.weights ⬝ᵥ (rockPaperScissors *ᵥ u.weights) = 0 := by
  calc p.weights ⬝ᵥ (rockPaperScissors *ᵥ u.weights)
      = ∑ i, p.weights i * (rockPaperScissors *ᵥ u.weights) i := rfl
    _ = 0 := by simp [rps_uniform_mulVec u hu]

private theorem rps_payoff_left (u : StdSimplex ℝ (Fin 3))
    (hu : ∀ i, u.weights i = 1 / 3) (q : StdSimplex ℝ (Fin 3)) :
    u.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights) = 0 := by
  have hexpand : u.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights)
      = ∑ j, (u.weights ᵥ* rockPaperScissors) j * q.weights j := by
    rw [Matrix.dot_mulVec_eq_sum_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
  rw [hexpand]
  simp [rps_uniform_vecMul u hu]

/-- Rock-paper-scissors has value zero. -/
theorem matrixGameValue_rockPaperScissors : matrixGameValue rockPaperScissors = 0 := by
  obtain ⟨u, hu⟩ := rpsUniform_exists
  have hle : matrixGameValue rockPaperScissors ≤ 0 := by
    have : Nonempty (Fin 3) := ⟨⟨0, by norm_num⟩⟩
    exact ciSup_le (fun p =>
      calc (⨅ q : StdSimplex ℝ (Fin 3),
            p.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights))
          ≤ p.weights ⬝ᵥ (rockPaperScissors *ᵥ u.weights) :=
            ciInf_le (bddBelow_payoff_left rockPaperScissors p) u
        _ = 0 := rps_payoff_right u hu p)
  have hinf0 : (⨅ q : StdSimplex ℝ (Fin 3),
      u.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights)) = 0 := by
    apply le_antisymm
    · exact ciInf_le_of_le (bddBelow_payoff_left rockPaperScissors u) u
        (rps_payoff_left u hu u).le
    · have : Nonempty (Fin 3) := ⟨⟨0, by norm_num⟩⟩
      exact le_ciInf (fun q => (rps_payoff_left u hu q).ge)
  have hge : 0 ≤ matrixGameValue rockPaperScissors :=
    le_ciSup_of_le (bddAbove_maximin_range rockPaperScissors u) u hinf0.ge
  exact le_antisymm hle hge

/-- In rock-paper-scissors the uniform strategy, with weight `1 / 3` on each action, is a maximin
strategy of the row player and a minimax strategy of the column player. -/
theorem rockPaperScissors_uniform_optimal :
    ∃ p q : StdSimplex ℝ (Fin 3), (∀ i, p.weights i = 1 / 3) ∧ (∀ j, q.weights j = 1 / 3) ∧
      IsMaximinStrategy rockPaperScissors p ∧ IsMinimaxStrategy rockPaperScissors q := by
  obtain ⟨u, hu⟩ := rpsUniform_exists
  refine ⟨u, u, hu, hu, ?_, ?_⟩
  · have hinf0 : (⨅ q : StdSimplex ℝ (Fin 3),
        u.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights)) = 0 := by
      apply le_antisymm
      · exact ciInf_le_of_le (bddBelow_payoff_left rockPaperScissors u) u
          (rps_payoff_left u hu u).le
      · have : Nonempty (Fin 3) := ⟨⟨0, by norm_num⟩⟩
        exact le_ciInf (fun q => (rps_payoff_left u hu q).ge)
    have hsup0 : (⨆ p : StdSimplex ℝ (Fin 3), ⨅ q : StdSimplex ℝ (Fin 3),
        p.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights)) = 0 :=
      matrixGameValue_rockPaperScissors
    change (⨅ q : StdSimplex ℝ (Fin 3),
        u.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights))
      = ⨆ p : StdSimplex ℝ (Fin 3), ⨅ q : StdSimplex ℝ (Fin 3),
        p.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights)
    rw [hinf0, hsup0]
  · have hsup0' : (⨆ p : StdSimplex ℝ (Fin 3),
        p.weights ⬝ᵥ (rockPaperScissors *ᵥ u.weights)) = 0 := by
      apply le_antisymm
      · have : Nonempty (Fin 3) := ⟨⟨0, by norm_num⟩⟩
        exact ciSup_le (fun p => (rps_payoff_right u hu p).le)
      · exact le_ciSup_of_le (bddAbove_payoff_right rockPaperScissors u) u
          (rps_payoff_right u hu u).ge
    have hminimax0 : (⨅ q' : StdSimplex ℝ (Fin 3), ⨆ p : StdSimplex ℝ (Fin 3),
        p.weights ⬝ᵥ (rockPaperScissors *ᵥ q'.weights)) = 0 := by
      have hmm := matrixGame_minimax (show 0 < 3 by norm_num) (show 0 < 3 by norm_num)
        rockPaperScissors
      have hval : (⨆ p : StdSimplex ℝ (Fin 3), ⨅ q : StdSimplex ℝ (Fin 3),
          p.weights ⬝ᵥ (rockPaperScissors *ᵥ q.weights)) = 0 :=
        matrixGameValue_rockPaperScissors
      rw [← hmm]
      exact hval
    change (⨆ p : StdSimplex ℝ (Fin 3),
        p.weights ⬝ᵥ (rockPaperScissors *ᵥ u.weights))
      = ⨅ q' : StdSimplex ℝ (Fin 3), ⨆ p : StdSimplex ℝ (Fin 3),
        p.weights ⬝ᵥ (rockPaperScissors *ᵥ q'.weights)
    rw [hsup0', hminimax0]

end MathlibExt.GameTheory.ZeroSumLP
