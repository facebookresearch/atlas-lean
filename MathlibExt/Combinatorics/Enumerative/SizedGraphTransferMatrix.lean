/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Nilpotent.Defs

/-! # Transfer matrices of sized graphs -/

@[expose] public section

namespace MetaMathlibExt

open Quiver
open scoped BigOperators

/-- Edge data for a weighted sized directed multigraph, with positive integer sizes and positive
real weights. The quiver has a separate type of edges `i ⟶ j` for each ordered pair of vertices,
so loops and parallel edges are allowed. For a finite graph both the vertex type and every edge
fiber are finite.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University
Press, 2009, §V.6.1, Definition V.7 and the following paragraph, printed p. 357. -/
structure SizedGraph (V : Type*) [Quiver V] where
  size : ∀ {i j : V}, (i ⟶ j) → ℕ
  weight : ∀ {i j : V}, (i ⟶ j) → ℝ
  size_pos : ∀ {i j : V} (e : i ⟶ j), 0 < size e
  weight_pos : ∀ {i j : V} (e : i ⟶ j), 0 < weight e

namespace SizedGraph

variable {V : Type*} [Quiver V]

/-- The size of a walk is the sum of its edge sizes (zero for an empty walk). Its length is
`Quiver.Path.length`, the number of edges, independent of their sizes.
Source: Flajolet and Sedgewick, *Analytic Combinatorics*, §V.6.1, printed p. 357, after
Definition V.7. -/
def walkSize (G : SizedGraph V) {i j : V} (p : Path i j) : ℕ :=
  p.addWeight G.size

/-- The weight of a walk is the product of its edge weights (one for an empty walk).
Source: Flajolet and Sedgewick, *Analytic Combinatorics*, §V.6.1, printed p. 357, after
Definition V.7. -/
def walkWeight (G : SizedGraph V) {i j : V} (p : Path i j) : ℝ :=
  p.weight G.weight

/-- **Transfer matrices of sized graphs.** For a weighted sized directed multigraph with finite
edge fibers, the row-`i`, column-`j` entry is the real polynomial `∑ (e : i ⟶ j), w(e) z^σ(e)`,
where `σ(e)` is the positive integer size and `w(e)` the positive real weight of `e`. Each
parallel edge contributes its own term; an absent edge fiber gives zero. This entry formula
also makes sense without a finiteness assumption on the vertex type. On a finite vertex type it
gives a transfer matrix: its coefficients are nonnegative, and evaluation at zero gives the
zero matrix, so it is proper.

Source: P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University
Press, 2009, §V.6.1, Definitions V.7–V.8 and Eq. (108), printed p. 357. -/
noncomputable def transferMatrix [∀ i j : V, Fintype (i ⟶ j)] (G : SizedGraph V) :
    Matrix V V (Polynomial ℝ) :=
  fun i j => ∑ e : i ⟶ j, Polynomial.monomial (G.size e) (G.weight e)

end SizedGraph

/-- A square matrix of real polynomials is a transfer matrix when all entry coefficients are
nonnegative. Source: Flajolet and Sedgewick, *Analytic Combinatorics*, §V.6.1, Definition V.8,
printed p. 357. -/
def IsTransferMatrix {V : Type*} (T : Matrix V V (Polynomial ℝ)) : Prop :=
  ∀ i j k, 0 ≤ (T i j).coeff k

/-- A transfer matrix is proper when evaluating all its entries at zero yields a nilpotent
matrix. Source: Flajolet and Sedgewick, *Analytic Combinatorics*, §V.6.1, Definition V.8,
printed p. 357. -/
def IsProperTransferMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V (Polynomial ℝ)) : Prop :=
  IsTransferMatrix T ∧ IsNilpotent (T.map fun p => p.eval 0)

namespace SizedGraph

variable {V : Type*} [Quiver V] [∀ i j : V, Fintype (i ⟶ j)]

/-- The transfer matrix of a weighted sized graph has nonnegative coefficients (derived here
from Eq. (108) and positivity of edge weights). -/
theorem isTransferMatrix (G : SizedGraph V) : IsTransferMatrix G.transferMatrix := by
  intro i j k
  simp only [transferMatrix, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  exact Finset.sum_nonneg fun e _ => by split <;> first | exact (G.weight_pos e).le | exact le_rfl

/-- Evaluation at zero of the transfer matrix of a sized graph is zero, since each edge size is
positive (derived here from Definition V.7 and Eq. (108)). -/
theorem transferMatrix_eval_zero (G : SizedGraph V) :
    (G.transferMatrix.map fun p => p.eval 0) = 0 := by
  ext i j
  change (G.transferMatrix i j).eval 0 = 0
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  simp [transferMatrix, fun e : i ⟶ j => (G.size_pos e).ne']

/-- The transfer matrix of a finite weighted sized graph is proper, as stated following
Eq. (108) of Flajolet and Sedgewick, *Analytic Combinatorics*, printed p. 357. -/
theorem isProperTransferMatrix [Fintype V] [DecidableEq V] (G : SizedGraph V) :
    IsProperTransferMatrix G.transferMatrix := by
  refine ⟨G.isTransferMatrix, 1, ?_⟩
  rw [pow_one, G.transferMatrix_eval_zero]

end SizedGraph

end MetaMathlibExt
