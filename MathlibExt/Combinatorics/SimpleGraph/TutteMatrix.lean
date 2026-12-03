/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Tutte matrix of a graph

For a simple graph on `Fin n` and a commutative coefficient ring, the Tutte matrix has one
formal variable per unordered pair of distinct vertices. An edge contributes its variable
above the diagonal and its negative below the diagonal; nonedges and the diagonal are zero.
The transpose is the negative of the matrix. In the determinant expansion every term is a
signed product of `n` polynomials of total degree at most one, so the determinant has total
degree at most `n`, also for the empty graph. As background, not proved here: for $n = 0$ the
empty determinant is one (`Matrix.det_isEmpty`), and both the zero polynomial and the constant
one have total degree zero (`MvPolynomial.totalDegree_zero`, `MvPolynomial.totalDegree_one`).

## References

* W. T. Tutte, *The Factorization of Linear Graphs*, Journal of the London Mathematical
  Society 22(2) (1947), pp. 107–111, §2 (pp. 108–109): independent upper-triangular
  indeterminates over the integers, with nonedge variables set to zero.
* L. Lovász, *On Determinants, Matchings, and Random Algorithms*, Fundamentals of Computation
  Theory (FCT 1979), Akademie-Verlag (1979), pp. 565–574, §2, Theorem 1 (p. 566): the matrix
  of an oriented graph. Here the vertex order fixes the orientation, and the variable type
  also includes pairs that are not edges.
* Anupam Gupta, *Graph Matchings II: Algebraic Algorithms*, chapter 8 of
  *Advanced Algorithms: notes for CMU 15-850 (Fall 2020)*, §8.2.1, Definition 8.9 (p. 83),
  https://www.cs.cmu.edu/~15850/notes/cmu850-f20.pdf, for the entry convention.
* `CSLibExt.Algorithms.Lean.Matrix.EdmondsMatrix`, `edmondsMatrix_det_totalDegree_le`,
  for the analogous total-degree argument using Mathlib's determinant expansion.
-/

namespace SimpleGraph

variable {n : ℕ} (R : Type*) [CommRing R] (G : SimpleGraph (Fin n))

/-- **The Tutte matrix of a graph.** For a simple graph `G` with its $n$ vertices ordered
as `Fin n` and a commutative coefficient ring `R`, use one formal variable $x_{ij}$ for
each pair $i<j$, including nonedges. For an edge at $(i,j)$ use $x_{ij}$ if $i<j$ and
$-x_{ji}$ if $j<i$. Nonedges, including the diagonal, have entry zero. If $n=0$ the
matrix is empty.

This uses the sign convention of Anupam Gupta, Definition 8.9 (p. 83), and allows any
commutative ring in place of the integers in W. T. Tutte, §2 (pp. 108–109). -/
public noncomputable def tutteMatrix :
    Matrix (Fin n) (Fin n) (MvPolynomial {p : Fin n × Fin n // p.1 < p.2} R) := by
  classical
  exact Matrix.of fun i j ↦
    if ha : G.Adj i j then
      if h : i < j then MvPolynomial.X ⟨(i, j), h⟩
      else -MvPolynomial.X ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h) ha.ne'⟩
    else 0

variable {G}

/-- **Tutte matrix entry above the diagonal.** For an edge `G.Adj i j` with `i < j` in a
simple graph on `Fin n`, the $(i,j)$ entry over a commutative ring `R` is $x_{ij}$. -/
public theorem tutteMatrix_apply_of_adj_of_lt {i j : Fin n} (ha : G.Adj i j) (h : i < j) :
    tutteMatrix R G i j = MvPolynomial.X ⟨(i, j), h⟩ := by
  classical
  simp [tutteMatrix, ha, h]

/-- **Tutte matrix entry below the diagonal.** For an edge `G.Adj i j` with `j < i` in a
simple graph on `Fin n`, the $(i,j)$ entry over a commutative ring `R` is $-x_{ji}$. -/
public theorem tutteMatrix_apply_of_adj_of_gt {i j : Fin n} (ha : G.Adj i j) (h : j < i) :
    tutteMatrix R G i j = -MvPolynomial.X ⟨(j, i), h⟩ := by
  classical
  simp [tutteMatrix, ha, h.not_gt]

/-- **Tutte matrix entry at a nonedge.** For `¬ G.Adj i j` in a simple graph on `Fin n`,
the $(i,j)$ entry over a commutative ring `R` is zero. This applies on the diagonal. -/
public theorem tutteMatrix_apply_of_not_adj {i j : Fin n} (ha : ¬ G.Adj i j) :
    tutteMatrix R G i j = 0 := by
  classical
  simp [tutteMatrix, ha]

variable (G)

/-- **Skew symmetry of the Tutte matrix.** For a simple graph on `Fin n` and a commutative
coefficient ring `R`, the transpose of its Tutte matrix equals its negative. -/
public theorem transpose_tutteMatrix : (tutteMatrix R G).transpose = -tutteMatrix R G := by
  refine Matrix.ext fun i j ↦ ?_
  change tutteMatrix R G j i = -tutteMatrix R G i j
  by_cases ha : G.Adj i j
  · rcases lt_or_gt_of_ne ha.ne with h | h
    · rw [tutteMatrix_apply_of_adj_of_gt R ha.symm h, tutteMatrix_apply_of_adj_of_lt R ha h]
    · rw [tutteMatrix_apply_of_adj_of_lt R ha.symm h, tutteMatrix_apply_of_adj_of_gt R ha h,
        neg_neg]
  · rw [tutteMatrix_apply_of_not_adj R (mt G.adj_symm ha), tutteMatrix_apply_of_not_adj R ha,
      neg_zero]

/-- **Total degree of the Tutte determinant.** For a simple graph on `Fin n` and a
commutative coefficient ring `R`, the total degree of its Tutte determinant is at most $n$. -/
public theorem totalDegree_det_tutteMatrix_le : (tutteMatrix R G).det.totalDegree ≤ n := by
  have hX (s : {p : Fin n × Fin n // p.1 < p.2}) :
      (MvPolynomial.X s : MvPolynomial _ R).totalDegree ≤ 1 := by
    simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single s 1) (1 : R)
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by
      by_cases ha : G.Adj (σ i) i
      · rcases lt_or_gt_of_ne ha.ne with h | h
        · rw [tutteMatrix_apply_of_adj_of_lt R ha h]
          exact hX _
        · rw [tutteMatrix_apply_of_adj_of_gt R ha h, MvPolynomial.totalDegree_neg]
          exact hX _
      · simp [tutteMatrix_apply_of_not_adj R ha]
    _ = n := by simp

end SimpleGraph
