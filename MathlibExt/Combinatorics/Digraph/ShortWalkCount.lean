/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Counting short walks in a finite directed multigraph -/

@[expose] public section

namespace Matrix

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- For a natural adjacency matrix `A` on a finite vertex type with decidable equality, sum
 `(A ^ k) u v` over `0 ≤ k < |V|`. Parallel arcs are counted separately, and the empty walk
 counts once from a vertex to itself. In a DAG these lengths include every directed path.
Sources: Maxfield, Xu and Ané, *A Dissimilarity Measure for Semidirected Networks*, §IV-A
 (path counts); the adjacency-matrix expansion is used here. -/
def shortWalkCount (A : Matrix V V ℕ) (u v : V) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card V), (A ^ k) u v

/-- A bijection of finite vertex types with decidable equality that preserves all natural arc
 multiplicities preserves the sum of the walk counts of lengths strictly below the vertex count.
Sources: Derived here by reindexing the adjacency-matrix powers in the finite walk sum. -/
theorem shortWalkCount_congr (e : V ≃ W) {A : Matrix V V ℕ} {B : Matrix W W ℕ}
    (h : ∀ u v, A u v = B (e u) (e v)) (u v : V) :
    A.shortWalkCount u v = B.shortWalkCount (e u) (e v) := by
  have he : Matrix.reindexRingEquiv ℕ e A = B := by
    ext x y
    simpa [Matrix.reindex_apply] using h (e.symm x) (e.symm y)
  unfold shortWalkCount
  rw [Fintype.card_congr e]
  apply Finset.sum_congr rfl
  intro k _
  have hp := congrArg (fun M : Matrix W W ℕ => M (e u) (e v))
    ((map_pow (Matrix.reindexRingEquiv ℕ e) A k).trans (congrArg (· ^ k) he))
  simpa [Matrix.reindex_apply] using hp

end Matrix
