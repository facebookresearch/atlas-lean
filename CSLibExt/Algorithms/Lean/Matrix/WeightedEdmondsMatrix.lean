/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatrix

/-!
# The weighted Edmonds matrix

Starting with a square bipartite graph, replace each symbolic edge variable by the integer
power of two specified by that edge's natural-number weight. The product of the chosen entries
for a perfect matching is the power of two of the sum of its edge weights. An isolating
assignment has a unique minimum-weight perfect matching, not merely a minimum weight value.

Source: K. Mulmuley, U. V. Vazirani and V. V. Vazirani, *Matching is as easy as matrix inversion*,
Combinatorica 7 (1987), 105–113, §4 (bipartite case), <https://doi.org/10.1007/BF02579206>.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Cslib.Algorithms.Lean.Matrix

variable {n : ℕ} (adj : Fin n → Fin n → Prop)

/-- An edge of the bipartite graph is a pair `(i, j)` with `adj i j`, where `i` indexes the
left vertex and `j` indexes the right vertex. Both vertex sets are indexed by `Fin n`. -/
abbrev EdmondsEdge := {e : Fin n × Fin n // adj e.1 e.2}

/-- A perfect matching of a square bipartite graph, represented by the permutation assigning
one left vertex `σ j` to each right vertex `j`. Every selected pair is an edge. This is the
column-to-row orientation of Mathlib's Leibniz determinant formula. -/
abbrev EdmondsPerfectMatching := {σ : Equiv.Perm (Fin n) // ∀ j, adj (σ j) j}

/-- The weight of a perfect matching is the sum of the natural-number weights of its chosen
edges, counted once each by indexing the right vertices. The empty matching has weight zero. -/
def edmondsMatchingWeight (w : EdmondsEdge adj → ℕ) (m : EdmondsPerfectMatching adj) : ℕ :=
  ∑ j, w ⟨(m.val j, j), m.property j⟩

/-- Edge weights on a square bipartite graph are isolating if exactly one perfect matching
attains the minimum total weight. This is false when no perfect matching exists. -/
def IsIsolatingEdmondsWeight (w : EdmondsEdge adj → ℕ) : Prop :=
  ∃! m : EdmondsPerfectMatching adj, ∀ m' : EdmondsPerfectMatching adj,
    edmondsMatchingWeight adj w m ≤ edmondsMatchingWeight adj w m'

/-- A natural-number edge weighting is isolating exactly when a perfect matching has
strictly smaller weight than every different perfect matching. -/
theorem isIsolatingEdmondsWeight_iff (w : EdmondsEdge adj → ℕ) :
    IsIsolatingEdmondsWeight adj w ↔
      ∃ m : EdmondsPerfectMatching adj, ∀ m' : EdmondsPerfectMatching adj, m' ≠ m →
        edmondsMatchingWeight adj w m < edmondsMatchingWeight adj w m' := by
  constructor
  · rintro ⟨m, hm, hu⟩
    refine ⟨m, fun m' hne => lt_of_le_of_ne (hm m') ?_⟩
    intro he
    exact hne (hu m' (fun a => he ▸ hm a))
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_, ?_⟩
    · intro m'
      by_cases he : m' = m
      · rw [he]
      · exact (hm m' he).le
    · intro m' hmin
      by_contra hne
      exact (not_lt_of_ge (hmin m)) (hm m' hne)

variable [DecidableRel adj]

/-- **Weighted Edmonds matrix.** Both vertex sets of a bipartite graph are indexed by
`Fin n`; the decidable relation `adj i j` means left vertex `i` is joined to right vertex `j`.
For natural-number weights on the edges, the integer entry `(i, j)` is `2 ^ w(i, j)` if
`(i, j)` is an edge and zero otherwise. In particular an edge of weight zero gives entry one,
not zero. Source: Mulmuley, Vazirani and Vazirani, §4, <https://doi.org/10.1007/BF02579206>. -/
def weightedEdmondsMatrix (w : EdmondsEdge adj → ℕ) : _root_.Matrix (Fin n) (Fin n) ℤ :=
  _root_.Matrix.of fun i j => if h : adj i j then (2 : ℤ) ^ w ⟨(i, j), h⟩ else 0

/-- The entry at an edge of weight `a` is `2 ^ a`. -/
@[simp] theorem weightedEdmondsMatrix_of_edge (w : EdmondsEdge adj → ℕ) {i j : Fin n}
    (h : adj i j) : weightedEdmondsMatrix adj w i j = (2 : ℤ) ^ w ⟨(i, j), h⟩ := by
  simp [weightedEdmondsMatrix, h]

/-- The entry at a nonedge is zero. -/
@[simp] theorem weightedEdmondsMatrix_of_nonedge (w : EdmondsEdge adj → ℕ) {i j : Fin n}
    (h : ¬ adj i j) : weightedEdmondsMatrix adj w i j = 0 := by
  simp [weightedEdmondsMatrix, h]

/-- An entry of the weighted integer matrix is nonzero exactly when its indices are adjacent.
This includes a weight-zero edge, whose entry is one. -/
theorem weightedEdmondsMatrix_ne_zero_iff (w : EdmondsEdge adj → ℕ) {i j : Fin n} :
    weightedEdmondsMatrix adj w i j ≠ 0 ↔ adj i j := by
  by_cases h : adj i j <;> simp [weightedEdmondsMatrix, h]

/-- Substituting `2 ^ w(e)` for each edge variable in the symbolic Edmonds matrix produces
its weighted integer matrix. Variables assigned to nonedges are unused and here are sent to zero. -/
theorem eval_edmondsMatrix_weighted (w : EdmondsEdge adj → ℕ) :
    (MvPolynomial.eval fun e : Fin n × Fin n =>
      if h : adj e.1 e.2 then (2 : ℤ) ^ w ⟨e, h⟩ else 0).mapMatrix (edmondsMatrix adj) =
      weightedEdmondsMatrix adj w := by
  ext i j
  by_cases h : adj i j <;>
    simp [RingHom.mapMatrix_apply, edmondsMatrix, weightedEdmondsMatrix, h]

/-- In the Leibniz determinant formula, the product before the sign of a perfect matching is
`2` to the power of its total edge weight. This includes the empty product, which is one. -/
theorem weightedEdmondsMatrix_prod_matching (w : EdmondsEdge adj → ℕ)
    (m : EdmondsPerfectMatching adj) :
    (∏ j, weightedEdmondsMatrix adj w (m.val j) j) = (2 : ℤ) ^ edmondsMatchingWeight adj w m := by
  simp only [weightedEdmondsMatrix_of_edge adj w (m.property _), edmondsMatchingWeight,
    Finset.prod_pow_eq_pow_sum]

/-- If a column-to-row permutation uses a nonedge, its product of matrix entries vanishes
before the sign in the Leibniz expansion. -/
theorem weightedEdmondsMatrix_prod_nonmatching (w : EdmondsEdge adj → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : ¬ ∀ j, adj (σ j) j) :
    (∏ j, weightedEdmondsMatrix adj w (σ j) j) = 0 := by
  classical
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (weightedEdmondsMatrix_of_nonedge adj w hj)

end Cslib.Algorithms.Lean.Matrix
