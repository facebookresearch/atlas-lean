/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction

/-!
# Edge and triangle densities of vertex-weighted fractional graphs

Following Nikiforov (*The number of cliques in graphs of given order and size*, Trans. Amer.
Math. Soc. 363 (2011), 1599-1618, arXiv:0710.2305), we work with a symmetric matrix
`A : Fin n → Fin n → ℝ` with zero diagonal and entries in `[0, 1]` (a *fractional graph*) and a
probability vector `x` of vertex weights. Its edge density and triangle density are the
homomorphism densities
`edgeDensity A x = ∑ i j, A i j x i x j` and
`triangleDensity A x = ∑ i j k, A i j A j k A i k x i x j x k`.
For the adjacency matrix of a simple graph on `n` vertices with uniform weights these are
`2 m / n ^ 2` and `6 T / n ^ 3`, where `m` is the number of edges and `T` the number of triangles.

The vertex-wise first derivatives used by the variational argument are `degree`
(`∂ edgeDensity / ∂ x i = 2 degree`), `triDegree` (`∂ triangleDensity / ∂ x i = 3 triDegree`)
and `codegree`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

open Finset

variable {n : ℕ}

/-- **Fractional graph.** A symmetric real matrix with zero diagonal and entries in `[0, 1]`. -/
structure IsFractionalGraph (A : Fin n → Fin n → ℝ) : Prop where
  diag : ∀ i, A i i = 0
  symm : ∀ i j, A i j = A j i
  nonneg : ∀ i j, 0 ≤ A i j
  le_one : ∀ i j, A i j ≤ 1

/-- **Probability vector.** Nonnegative vertex weights summing to `1`. -/
structure IsProbVec (x : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  sum_eq_one : ∑ i, x i = 1

/-- **Edge density** of a vertex-weighted fractional graph: `∑ i j, A i j x i x j`. -/
noncomputable def edgeDensity (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * x i * x j

/-- **Triangle density** of a vertex-weighted fractional graph:
`∑ i j k, A i j A j k A i k x i x j x k`. -/
noncomputable def triangleDensity (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, A i j * A j k * A i k * x i * x j * x k

/-- **Weighted degree** of a vertex: `∑ j, A i j x j`. -/
noncomputable def degree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, A i j * x j

/-- **Weighted triangle degree** of a vertex: `∑ j k, A i j A j k A i k x j x k`. -/
noncomputable def triDegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, ∑ k, A i j * A j k * A i k * x j * x k

/-- **Weighted codegree** of two vertices: `∑ k, A i k A j k x k`. -/
noncomputable def codegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, A i k * A j k * x k

/-- The adjacency matrix of the complete graph on `Fin n`. -/
noncomputable def completeGraph : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else 1

/-- The real adjacency matrix of a simple graph on `Fin n`. -/
noncomputable def adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → Fin n → ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-! ### Basic properties -/

theorem isFractionalGraph_completeGraph : IsFractionalGraph (completeGraph (n := n)) := by
  sorry

theorem isFractionalGraph_adjMatrix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsFractionalGraph (adjMatrix G) := by
  sorry

theorem isProbVec_uniform (hn : 0 < n) : IsProbVec (fun _ : Fin n => (n : ℝ)⁻¹) := by
  sorry

theorem IsFractionalGraph.smul {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) : IsFractionalGraph (fun i j => α * A i j) := by
  sorry

theorem edgeDensity_smul (α : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    edgeDensity (fun i j => α * A i j) x = α * edgeDensity A x := by
  sorry

theorem triangleDensity_smul (α : ℝ) (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    triangleDensity (fun i j => α * A i j) x = α ^ 3 * triangleDensity A x := by
  sorry

theorem edgeDensity_nonneg {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (hA : IsFractionalGraph A)
    (hx : IsProbVec x) : 0 ≤ edgeDensity A x := by
  sorry

theorem triangleDensity_nonneg {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hA : IsFractionalGraph A) (hx : IsProbVec x) : 0 ≤ triangleDensity A x := by
  sorry

/-- The edge density of a weighted fractional graph is less than `1`. -/
theorem edgeDensity_lt_one {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ} (hA : IsFractionalGraph A)
    (hx : IsProbVec x) : edgeDensity A x < 1 := by
  sorry

/-- Euler's identity for the edge density. -/
theorem sum_mul_degree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i, x i * degree A x i = edgeDensity A x := by
  sorry

/-- Euler's identity for the triangle density. -/
theorem sum_mul_triDegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i, x i * triDegree A x i = triangleDensity A x := by
  sorry

theorem triDegree_eq_sum_codegree (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    triDegree A x i = ∑ j, A i j * x j * codegree A x i j := by
  sorry

/-! ### Exact expansions under perturbations -/

/-- The edge density is quadratic in the weights. -/
theorem edgeDensity_add {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) :
    edgeDensity A (x + Δ) =
      edgeDensity A x + 2 * ∑ i, Δ i * degree A x i + edgeDensity A Δ := by
  sorry

/-- The triangle density is cubic in the weights. -/
theorem triangleDensity_add {A : Fin n → Fin n → ℝ} (hA : ∀ i j, A i j = A j i)
    (x Δ : Fin n → ℝ) :
    triangleDensity A (x + Δ) =
      triangleDensity A x + 3 * ∑ i, Δ i * triDegree A x i +
        3 * ∑ i, x i * triDegree A Δ i + triangleDensity A Δ := by
  sorry

/-- The matrix `A` with the symmetric pair of entries at `(p, q)` and `(q, p)` set to `b`. -/
noncomputable def setPair (A : Fin n → Fin n → ℝ) (p q : Fin n) (b : ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then b else A i j

theorem IsFractionalGraph.setPair {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    {p q : Fin n} (hpq : p ≠ q) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsFractionalGraph (setPair A p q b) := by
  sorry

/-- The edge density is affine in one symmetric pair of entries. -/
theorem edgeDensity_setPair {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A) {p q : Fin n}
    (hpq : p ≠ q) (b : ℝ) (x : Fin n → ℝ) :
    edgeDensity (setPair A p q b) x = edgeDensity A x + 2 * (b - A p q) * x p * x q := by
  sorry

/-- The triangle density is affine in one symmetric pair of entries. -/
theorem triangleDensity_setPair {A : Fin n → Fin n → ℝ} (hA : IsFractionalGraph A)
    {p q : Fin n} (hpq : p ≠ q) (b : ℝ) (x : Fin n → ℝ) :
    triangleDensity (setPair A p q b) x =
      triangleDensity A x + 6 * (b - A p q) * x p * x q * codegree A x p q := by
  sorry

/-! ### Deleting a vertex of weight zero -/

theorem IsFractionalGraph.succAbove {A : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hA : IsFractionalGraph A) (i : Fin (n + 1)) :
    IsFractionalGraph (fun a b => A (i.succAbove a) (i.succAbove b)) := by
  sorry

theorem IsProbVec.succAbove {x : Fin (n + 1) → ℝ} (hx : IsProbVec x) {i : Fin (n + 1)}
    (hxi : x i = 0) : IsProbVec (fun a => x (i.succAbove a)) := by
  sorry

theorem edgeDensity_succAbove (A : Fin (n + 1) → Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hxi : x i = 0) :
    edgeDensity (fun a b => A (i.succAbove a) (i.succAbove b)) (fun a => x (i.succAbove a)) =
      edgeDensity A x := by
  sorry

theorem triangleDensity_succAbove (A : Fin (n + 1) → Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hxi : x i = 0) :
    triangleDensity (fun a b => A (i.succAbove a) (i.succAbove b))
        (fun a => x (i.succAbove a)) =
      triangleDensity A x := by
  sorry

/-! ### Goodman's bound for weighted fractional graphs -/

/-- **Goodman's bound** `t ≥ e (2 e - 1)` for vertex-weighted fractional graphs. -/
theorem edgeDensity_mul_le_triangleDensity {A : Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hA : IsFractionalGraph A) (hx : IsProbVec x) :
    edgeDensity A x * (2 * edgeDensity A x - 1) ≤ triangleDensity A x := by
  sorry

/-! ### Complete graphs -/

theorem edgeDensity_completeGraph {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    edgeDensity completeGraph x = 1 - ∑ i, x i ^ 2 := by
  sorry

theorem triangleDensity_completeGraph {x : Fin n → ℝ} (hx : ∑ i, x i = 1) :
    triangleDensity completeGraph x = 1 - 3 * ∑ i, x i ^ 2 + 2 * ∑ i, x i ^ 3 := by
  sorry

/-! ### Simple graphs with uniform weights -/

theorem edgeDensity_adjMatrix_uniform (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeDensity (adjMatrix G) (fun _ => (n : ℝ)⁻¹) = 2 * (#G.edgeFinset : ℝ) / (n : ℝ) ^ 2 := by
  sorry

theorem triangleDensity_adjMatrix_uniform (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    triangleDensity (adjMatrix G) (fun _ => (n : ℝ)⁻¹) =
      6 * (#(G.cliqueFinset 3) : ℝ) / (n : ℝ) ^ 3 := by
  sorry

end MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
