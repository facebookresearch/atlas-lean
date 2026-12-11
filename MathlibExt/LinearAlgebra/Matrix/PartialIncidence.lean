/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Incidence matrices for a partial assignment of columns to rows

Several columns may contribute to one row. Unassigned columns contribute to no row.
-/

@[expose] public section

namespace Matrix

/-- For a partially defined assignment `p : J → Option I`, with decidable equality of rows,
put a one at `(i,j)` if `p j = some i` and a zero otherwise, over any type with zero and one.
In particular an unassigned column is zero.

Sources: Grindstaff and Owen, *Geometric comparison of phylogenetic trees with different leaf
sets*, arXiv:1807.04235, Definition 2.4 and §3.3.2, equation (1); abstracted here. -/
def partialIncidence {I J : Type*} [DecidableEq I] (p : J → Option I) (R : Type*)
    [Zero R] [One R] : Matrix I J R := of fun i j => if p j = some i then 1 else 0

/-- For finitely many columns, decidable equality of rows, a partial assignment `p` and
semiring-valued weights `w`, the `i`th output is the sum over columns assigned to `i`.

Sources: Grindstaff and Owen, arXiv:1807.04235, §3.3.2, equation (1); derived here. -/
theorem partialIncidence_mulVec_apply {I J R : Type*} [DecidableEq I] [Fintype J] [Semiring R]
    (p : J → Option I) (w : J → R) (i : I) :
    ((partialIncidence p R).mulVec w) i = ∑ j ∈ Finset.univ.filter (p · = some i), w j := by
  simp [partialIncidence, mulVec, dotProduct, Finset.sum_filter, ite_mul]

/-- For a finite column type and decidable row equality, a partial assignment acting on
nonnegative real weights has positive output at `i` exactly when some positive-weight column
is assigned to `i`. This formulation works over any canonically ordered semiring.

Sources: Grindstaff and Owen, arXiv:1807.04235, Lemma 3.7 and equation (1); derived here. -/
theorem partialIncidence_mulVec_pos_iff {I J R : Type*} [DecidableEq I] [Fintype J] [Semiring R]
    [PartialOrder R] [CanonicallyOrderedAdd R] (p : J → Option I) (w : J → R) (i : I) :
    0 < ((partialIncidence p R).mulVec w) i ↔ ∃ j, p j = some i ∧ 0 < w j := by
  simp [partialIncidence_mulVec_apply, Finset.sum_pos_iff]

/-- For finite row and column types, decidable equality of rows, weights `w` and test weights
`g` in a semiring, the weighted sum of the projected coordinates equals the column sum with
`g` pulled back by the assignment, using zero on unassigned columns.

Sources: Grindstaff and Owen, arXiv:1807.04235, Proposition 2.5 and equation (1); derived here. -/
theorem sum_mul_partialIncidence_mulVec {I J R : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    [Semiring R] (p : J → Option I) (w : J → R) (g : I → R) :
    ∑ i, g i * ((partialIncidence p R).mulVec w) i = ∑ j, (p j).elim 0 g * w j := by
  simp_rw [partialIncidence_mulVec_apply, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : p j with
  | none => simp [h]
  | some i => simp [h, mul_ite]

end Matrix
