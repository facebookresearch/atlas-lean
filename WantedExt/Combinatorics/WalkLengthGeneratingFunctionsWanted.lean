/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.LinearAlgebra.Matrix.AdjMatrixPowWalk

@[expose] public section

namespace MetaMathlibExt

open scoped BigOperators

def walkGenMatrix {k : ℕ} {R : Type*} [CommSemiring R] (G : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k) (Fin k) (PowerSeries R) :=
  Matrix.of fun (i j : Fin k) => PowerSeries.mk fun (n : ℕ) =>
    ∑ p ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => (Finset.univ : Finset (Fin k)))).filter
      (fun p => p 0 = i ∧ p (Fin.last n) = j),
      ∏ t : Fin n, G (p t.castSucc) (p t.succ)

noncomputable def walkGenDenominator {k : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k) (Fin k) (PowerSeries R) :=
  1 - (PowerSeries.X : PowerSeries R) • G.map PowerSeries.C

/-- **Walk length generating functions (transfer-matrix method).** Let $R$ be a commutative ring
and $G$ a $k \times k$ matrix over $R$, the weighted adjacency matrix of a weighted digraph on
$k$ vertices (finiteness is `Fin k`; loops are permitted and absent edges have weight zero, so
$G$ is arbitrary; $R$ covers real weights and rings of independent indeterminates). Let $F$ be
the matrix of formal power series whose $(i, j)$ entry has $n$-th coefficient the sum of the
product weights of all $n$-step walks from $i$ to $j$. Then the $n$-th coefficient of $F_{ij}$
equals $(G^n)_{ij}$ (the conclusion of `adjMatrix_pow_weighted_walk_sum`), so
$F = \sum_{n \ge 0} z^n G^n$; $F$ equals $(I - zG)^{-1}$: both $(I - zG) F = 1$ and
$F (I - zG) = 1$ hold. Moreover $\det(I - zG) \cdot F = adj(I - zG)$, the constant coefficient
of $F$ is the identity matrix, and the constant coefficient of $\det(I - zG)$ is $1$.

Source: Philippe Flajolet and Robert Sedgewick, _Analytic Combinatorics_, first edition,
Cambridge University Press, 2009, §V.5.1, (78)–(79), Proposition V.6(i), (80) and proof
(adjugate convention), printed pp. 336–338, https://ac.cs.princeton.edu/home/AC.pdf; Robin
Pemantle, Mark C. Wilson and Stephen Melczer, _Analytic Combinatorics in Several Variables_,
expanded second edition, Cambridge University Press, 2024, §12.4, opening transfer-matrix
identity before Example 12.10, printed p. 410,
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410. -/
public theorem_wanted walkGenMatrix_transferMatrix {k : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin k) (Fin k) R) :
    (∀ (n : ℕ) (i j : Fin k),
      PowerSeries.coeff n (walkGenMatrix G i j) = (G ^ n) i j) ∧
    Matrix.map (walkGenMatrix G) PowerSeries.constantCoeff = 1 ∧
    walkGenDenominator G * walkGenMatrix G = 1 ∧
    walkGenMatrix G * walkGenDenominator G = 1 ∧
    Matrix.det (walkGenDenominator G) • walkGenMatrix G =
      Matrix.adjugate (walkGenDenominator G) ∧
    PowerSeries.constantCoeff (Matrix.det (walkGenDenominator G)) = 1

end MetaMathlibExt
