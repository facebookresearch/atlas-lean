/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace MetaMathlibExt.ComputerScience.DegreePlusOneListColoringWanted

open scoped BigOperators

/-- Delete from a vertex's palette the colors assigned to its colored neighbors. -/
def residualPalette {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset ℕ) (colored : Finset (Fin n)) (χ : Fin n → ℕ)
    (v : Fin n) : Finset ℕ :=
  S v \ ((G.neighborFinset v ∩ colored).image χ)

/-- **Degree-plus-one list coloring (D1LC).** For a finite simple graph, every palette has at
least one more distinct color than its vertex's degree. Every such instance has a proper list
coloring; greedily taking the least unblocked color works in any vertex order.

Palettes can be truncated to exactly degree plus one, and every coloring from the truncated
palettes solves the original instance. Their union has at most the sum of these sizes, which is
at most the square of the vertex count; its colors can be injectively renamed to `1, …, n²`
(the displayed embedding uses `Fin (n²)`, with a label read as its value plus one).
Uniform palettes `1, …, Δ + 1` satisfy the condition when every degree is at most `Δ`.
Deleting colored vertices and their colors from neighboring palettes preserves D1LC, and the
residual palettes can again be truncated to exact size. No connectivity assumption is imposed;
vertex numbering and the permutation describing the processing order are arbitrary. Natural
number colors represent arbitrary finite palettes after an injective renaming.

Sources: Halldórsson, Kuhn, Nolin and Tonoyan, "Near-Optimal Distributed Degree+1 Coloring",
STOC 2022, https://arxiv.org/abs/2112.00604; Alon and Assadi, "Palette Sparsification Beyond
(Delta+1) Vertex Coloring", APPROX/RANDOM 2020, https://arxiv.org/abs/2006.10456; Ghaffari and
Kuhn, "Deterministic Distributed Vertex Coloring: Simpler, Faster, and without Network
Decomposition", FOCS 2021, https://arxiv.org/abs/2011.04511. -/
public theorem_wanted degreePlusOneListColoring_specification
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset ℕ) (hS : ∀ v, G.degree v + 1 ≤ (S v).card) :
    (∀ order : Equiv.Perm (Fin n), ∃ χ : G.Coloring ℕ,
      (∀ v, χ v ∈ S v) ∧
      (∀ v, (((G.neighborFinset v).filter
        (fun u => order.symm u < order.symm v)).image χ).card ≤ G.degree v) ∧
      ∀ v d, d ∈ S v →
        (∀ u, G.Adj u v → order.symm u < order.symm v → χ u ≠ d) → χ v ≤ d) ∧
    (∃ T : Fin n → Finset ℕ,
      (∀ v, T v ⊆ S v ∧ (T v).card = G.degree v + 1) ∧
      (∀ χ : G.Coloring ℕ, (∀ v, χ v ∈ T v) → ∀ v, χ v ∈ S v) ∧
      (Finset.univ.biUnion T).card ≤ ∑ v, (G.degree v + 1) ∧
      (∑ v, (G.degree v + 1)) ≤ n ^ 2 ∧
      Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (n ^ 2))) ∧
    (∀ Δ : ℕ, (∀ v, G.degree v ≤ Δ) →
      ∀ v, G.degree v + 1 ≤ (Finset.Icc 1 (Δ + 1)).card) ∧
    (∀ (colored : Finset (Fin n)) (χ : Fin n → ℕ),
      ∀ v : {v : Fin n // v ∉ colored},
        (G.induce {v : Fin n | v ∉ colored}).degree v + 1 ≤
          (residualPalette G S colored χ v.val).card ∧
        ∃ T : Finset ℕ, T ⊆ residualPalette G S colored χ v.val ∧
          T.card = (G.induce {v : Fin n | v ∉ colored}).degree v + 1)

end MetaMathlibExt.ComputerScience.DegreePlusOneListColoringWanted
