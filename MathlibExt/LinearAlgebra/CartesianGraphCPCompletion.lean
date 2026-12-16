/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Filter.Extr

/-!
# A masked CP completion problem on three graph factors

Source: Z. Li, T. Song, J. Yong and R. Kuang, *Imputation of spatially-resolved transcriptomes
by graph-regularized tensor completion*, PLOS Computational Biology 17 (2021), e1008218,
Proposition 1 and equations (1)–(3). The source's model takes path graphs on the two grid axes
and a weight `μ ∈ [0, 1]`; `IsSolution` takes any graphs and any `μ ≥ 0`, with the source's model
as the instance.
-/

@[expose] public section

open Matrix
open scoped BigOperators NNReal

namespace CartesianGraphCPCompletion

/-- A mode factor has one row per vertex and one column per CP component. -/
abbrev Factor (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ

/-- Product-graph vertex order `(x, y, p)`, with the first tensor mode `p` varying fastest. -/
abbrev Vertex (p y x : ℕ) := Fin x × Fin y × Fin p

variable {p y x r : ℕ}

/-- Vectorization of the sum of `r` outer products, without requiring the representation to be
minimal. The factor arguments are in tensor order `(p, y, x)`. -/
noncomputable def fit (A : Factor p r) (B : Factor y r) (C : Factor x r) (u : Vertex p y x) : ℝ :=
  ∑ k, A u.2.2 k * B u.2.1 k * C u.1 k

open Classical in
/-- The unhalved Dirichlet energy of a vector on the product vertices. -/
noncomputable def energy (G : SimpleGraph (Vertex p y x)) (v : Vertex p y x → ℝ) : ℝ :=
  v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v)

open Classical in
/-- **Dirichlet energy as a sum over edges.** The energy of `v` on `G` is half the sum of
`(v u - v w)²` over ordered pairs of adjacent vertices, so each undirected edge counts once. -/
theorem energy_eq_sum_adj (G : SimpleGraph (Vertex p y x)) (v : Vertex p y x → ℝ) :
    energy G v = (∑ u, ∑ w, if G.Adj u w then (v u - v w) ^ 2 else 0) / 2 := by
  rw [energy, ← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

/-- The observed-entry half squared error. Entries outside `Ω` play no part in the fit. -/
noncomputable def dataLoss (Ω : Finset (Vertex p y x)) (T v : Vertex p y x → ℝ) : ℝ :=
  (∑ u ∈ Ω, (T u - v u) ^ 2) / 2

/-- The masked data loss plus `μ` times the half-energy on the Cartesian (box) product graph. -/
noncomputable def objective (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y))
    (Gx : SimpleGraph (Fin x)) (Ω : Finset (Vertex p y x)) (T : Vertex p y x → ℝ) (μ : ℝ)
    (A : Factor p r) (B : Factor y r) (C : Factor x r) : ℝ :=
  let v := fit A B C
  dataLoss Ω T v + μ * (energy (Gx □ (Gy □ Gp)) v / 2)

/-- A solution to the constrained CP completion problem: a nonnegative triple minimizing the
objective, with graphs `Gp`, `Gy` and `Gx` on the three axes, nonnegative data and a weight
`μ ≥ 0`, over *all* nonnegative triples with `r` columns. -/
def IsSolution (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x))
    (Ω : Finset (Vertex p y x)) (T : Vertex p y x → ℝ≥0) (μ : ℝ≥0)
    (A : Factor p r) (B : Factor y r) (C : Factor x r) : Prop :=
  let feasible : Set (Factor p r × Factor y r × Factor x r) :=
    {U | (∀ a k, 0 ≤ U.1 a k) ∧ (∀ b k, 0 ≤ U.2.1 b k) ∧ (∀ c k, 0 ≤ U.2.2 c k)}
  (A, B, C) ∈ feasible ∧ IsMinOn (fun U => objective Gp Gy Gx Ω (fun u => (T u : ℝ)) μ
      U.1 U.2.1 U.2.2) feasible (A, B, C)

end CartesianGraphCPCompletion
