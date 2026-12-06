/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation

/-!
# Vector colorings and the vector chromatic number

Vector colorings, their attained minima, and the semidefinite characterization of the
vector chromatic number.
-/

@[expose] public section

namespace SimpleGraph

/-- A vector `k`-coloring assigns unit vectors in dimension equal to the number of vertices,
with inner product at most `-1 / (k - 1)` on every edge. -/
def IsVectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℝ)
    (u : V → EuclideanSpace ℝ (Fin (Fintype.card V))) : Prop :=
  1 < k ∧ (∀ v, ‖u v‖ = 1) ∧ ∀ i j, G.Adj i j → inner ℝ (u i) (u j) ≤ -1 / (k - 1)

/-- A strict vector `k`-coloring has inner product exactly `-1 / (k - 1)` on every edge. -/
def IsStrictVectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℝ)
    (u : V → EuclideanSpace ℝ (Fin (Fintype.card V))) : Prop :=
  1 < k ∧ (∀ v, ‖u v‖ = 1) ∧ ∀ i j, G.Adj i j → inner ℝ (u i) (u j) = -1 / (k - 1)

/-- The infimum of the real parameters admitting a vector coloring. For a nonempty finite
graph with an edge, `vectorChromaticNumber_isLeast_and_sdp` records that it is a minimum. -/
noncomputable def vectorChromaticNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {k : ℝ | ∃ u, G.IsVectorColoring k u}

/-- The infimum of the real parameters admitting a strict vector coloring. For a nonempty
finite graph with an edge, `vectorChromaticNumber_isLeast_and_sdp` records attainment. -/
noncomputable def strictVectorChromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℝ :=
  sInf {k : ℝ | ∃ u, G.IsStrictVectorColoring k u}

/-- Feasibility for the vector-coloring SDP: positive semidefiniteness, unit diagonal,
and entries at most `α` on edges. -/
def VectorColoringSDPFeasible {V : Type*} (G : SimpleGraph V) (α : ℝ)
    (M : Matrix V V ℝ) : Prop :=
  MathlibExt.Combinatorics.Optimization.GoemansWilliamson.SDPFeasible M ∧
    ∀ i j, G.Adj i j → M i j ≤ α

/-- For a finite simple graph with at least one vertex and at least one edge, the vector
and strict vector chromatic numbers are the smallest real parameters admitting their
respective colorings, and both minima are attained. The SDP minimizing `α` over positive
semidefinite matrices with unit diagonal and edge entries at most `α` attains its minimum
at `α = -1 / (vectorChromaticNumber G - 1)`. The vectors have dimension `Fintype.card V`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), https://arxiv.org/abs/cs/9812008. -/
theorem_wanted vectorChromaticNumber_isLeast_and_sdp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 1 ≤ Fintype.card V) (hE : ∃ i j, G.Adj i j) :
    IsLeast {k : ℝ | ∃ u, G.IsVectorColoring k u} G.vectorChromaticNumber ∧
      IsLeast {k : ℝ | ∃ u, G.IsStrictVectorColoring k u} G.strictVectorChromaticNumber ∧
      IsLeast {α : ℝ | ∃ M, G.VectorColoringSDPFeasible α M}
        (-1 / (G.vectorChromaticNumber - 1))

end SimpleGraph
