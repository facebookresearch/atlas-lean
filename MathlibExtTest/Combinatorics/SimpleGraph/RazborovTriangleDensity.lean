/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity
import Mathlib.Tactic.NormNum

/-!
# Tests for Razborov's minimum triangle density theorem

The weighted bound is tight for the triangle `K₃` with uniform weights, the balanced complete
tripartite graphon: its edge density is `2/3` and its triangle density is `2/9 = h(2/3)`.
-/

open Finset MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleFunction
  MathlibExt.Combinatorics.SimpleGraph.RazborovTriangleDensity

namespace MathlibExtTest.Combinatorics.SimpleGraph.RazborovTriangleDensity

/-- `K₃` with uniform weights has edge density `2/3`. -/
example :
    edgeDensity ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ => ((3 : ℕ) : ℝ)⁻¹) = 2 / 3 := by
  rw [edgeDensity_adjMatrix_uniform]
  have h : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
  rw [h]
  norm_num

/-- `K₃` with uniform weights has triangle density `2/9`. -/
example :
    triangleDensity ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ => ((3 : ℕ) : ℝ)⁻¹) =
      2 / 9 := by
  rw [triangleDensity_adjMatrix_uniform]
  have h : #((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3) = 1 := by decide
  rw [h]
  norm_num

/-- Razborov's function at `2/3` is `2/9`, so the weighted bound is tight for `K₃`. -/
example : razborovTriangleDensity (2 / 3) = 2 / 9 := by
  have h := razborovTriangleDensity_one_sub_inv (t := 2) le_rfl
  norm_num at h
  exact h

/-- The weighted bound applied to `K₃` with uniform weights. -/
example :
    razborovTriangleDensity
        (edgeDensity ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ => ((3 : ℕ) : ℝ)⁻¹)) ≤
      triangleDensity ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ) (fun _ => ((3 : ℕ) : ℝ)⁻¹) :=
  razborovTriangleDensity_le_triangleDensity (isFractionalGraph_adjMatrix _)
    (isProbVec_uniform (by norm_num))

/-- The finite form at edge density `2/3` and tolerance `1/10`. -/
example :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 / 3 * (n.choose 2 : ℝ) ≤ (#G.edgeFinset : ℝ) →
        (razborovTriangleDensity (2 / 3) - 1 / 10) * (n.choose 3 : ℝ) ≤
          (#(G.cliqueFinset 3) : ℝ) :=
  razborov_minimum_triangle_density (2 / 3) (by norm_num) (by norm_num) (1 / 10) (by norm_num)

end MathlibExtTest.Combinatorics.SimpleGraph.RazborovTriangleDensity
