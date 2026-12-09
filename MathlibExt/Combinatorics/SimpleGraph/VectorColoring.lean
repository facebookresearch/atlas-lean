/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Combinatorics.Optimization.MaxCutRelaxation

/-!
# Vector colorings and the vector chromatic number

Vector colorings and strict vector colorings of a finite simple graph, the vector and strict
vector chromatic numbers as infima of their parameters, and feasibility for the vector-coloring
semidefinite program (Karger, Motwani and Sudan, J. ACM 45 (1998)).
-/

@[expose] public section

namespace SimpleGraph

/-- A vector `k`-coloring of `G`, for a real parameter `k > 1`, assigns to each vertex a unit
vector in `EuclideanSpace ℝ (Fin (Fintype.card V))`, dimension equal to the number of vertices,
such that the vectors at the ends of every edge have inner product at most `-1 / (k - 1)`. -/
def IsVectorColoring {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℝ)
    (u : V → EuclideanSpace ℝ (Fin (Fintype.card V))) : Prop :=
  1 < k ∧ (∀ v, ‖u v‖ = 1) ∧ ∀ i j, G.Adj i j → inner ℝ (u i) (u j) ≤ -1 / (k - 1)

/-- A strict vector `k`-coloring of `G`, for a real parameter `k > 1`, assigns to each vertex a
unit vector in `EuclideanSpace ℝ (Fin (Fintype.card V))`, dimension equal to the number of
vertices, such that the vectors at the ends of every edge have inner product exactly
`-1 / (k - 1)`. -/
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

end SimpleGraph
