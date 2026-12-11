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
  cases p j with
  | none => simp
  | some i => simp [mul_ite]

/-- For finitely many columns, decidable equality of rows, and weights in a canonically
ordered semiring, a row vector `w` has a preimage supported on allowed columns `O` exactly
when every positive row of `w` has at least one allowed column assigned to it.

Sources: Grindstaff and Owen, arXiv:1807.04235, Lemma 3.7 and §3.3.2; the closed-orthant
feasibility criterion is derived here for an arbitrary partial assignment. -/
theorem exists_partialIncidence_mulVec_eq {I J R : Type*} [DecidableEq I] [Fintype J] [Semiring R]
    [PartialOrder R] [CanonicallyOrderedAdd R] (p : J → Option I) (O : Set J) (w : I → R) :
    (∃ v : J → R, (∀ j ∉ O, v j = 0) ∧ (partialIncidence p R).mulVec v = w) ↔
      ∀ i, 0 < w i → ∃ j ∈ O, p j = some i := by
  classical
  constructor
  · rintro ⟨v, hv, rfl⟩ i hi
    obtain ⟨j, hj, hp⟩ := (partialIncidence_mulVec_pos_iff p v i).mp hi
    exact ⟨j, by by_contra h; exact hp.ne' (hv j h), hj⟩
  · intro h
    let pick (i : I) : Option J := if e : ∃ j ∈ O, p j = some i then some e.choose else none
    let v (j : J) : R := (p j).elim 0 fun i => if pick i = some j then w i else 0
    refine ⟨v, ?_, ?_⟩
    · intro j hj
      cases hp : p j with
      | none => simp [v, hp]
      | some i =>
        by_cases e : ∃ j ∈ O, p j = some i
        · have hne : e.choose ≠ j := fun he => hj (he ▸ e.choose_spec.1)
          simp [v, hp, pick, e, hne]
        · simp [v, hp, pick, e]
    · funext i
      rw [partialIncidence_mulVec_apply]
      calc
        _ = ∑ j ∈ Finset.univ.filter (p · = some i), if pick i = some j then w i else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [v, (Finset.mem_filter.mp hj).2]
        _ = w i := by
          by_cases e : ∃ j ∈ O, p j = some i
          · simp [pick, e, e.choose_spec.2]
          · have hw : w i = 0 := by by_contra hn; exact e (h i (pos_iff_ne_zero.mpr hn))
            simp [hw]

end Matrix
