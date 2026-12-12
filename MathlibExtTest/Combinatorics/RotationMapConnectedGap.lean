/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapConnectedGap

@[expose] public section

open Matrix MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.RotationMapConnectedGap

/-- One edge between the two vertices of `Fin 2`, plus a loop at each: label `false` is the loop,
label `true` crosses the edge. -/
def edgeWithLoops : RotationMap (Fin 2) Bool where
  rot p := if p.2 then (p.1 + 1, true) else p
  rot_rot p := by
    obtain ⟨v, b⟩ := p
    cases b <;> revert v <;> decide

theorem edgeWithLoops_reachable (u v : Fin 2) : edgeWithLoops.Reachable u v := by
  fin_cases u <;> fin_cases v
  · exact ⟨[], rfl⟩
  · exact ⟨[true], rfl⟩
  · exact ⟨[true], rfl⟩
  · exact ⟨[], rfl⟩

theorem edgeWithLoops_loop (v : Fin 2) : ∃ i, edgeWithLoops.rot (v, i) = (v, i) :=
  ⟨false, rfl⟩

theorem edgeWithLoops_selfLoop (v : Fin 2) : ∃ i, (edgeWithLoops.rot (v, i)).1 = v :=
  ⟨false, rfl⟩

/-- The connected-gap bound for this graph: `λ ≤ 1 - 1 / (2 · 2 · 2²) = 15/16`. -/
theorem edgeWithLoops_isNDLambdaGraph : edgeWithLoops.IsNDLambdaGraph (15 / 16) := by
  have h := isNDLambdaGraph_of_reachable_of_loop edgeWithLoops edgeWithLoops_reachable
    edgeWithLoops_loop
  have e : (1 : ℝ) - 1 / (2 * Fintype.card Bool * Fintype.card (Fin 2) ^ 2) = 15 / 16 := by
    simp only [Fintype.card_bool, Fintype.card_fin]
    norm_num
  rwa [e] at h

/-- The Poincaré-type inequality on this graph. -/
example (x : Fin 2 → ℝ) (hx : ∑ v, x v = 0) :
    x ⬝ᵥ x ≤ (Fintype.card (Fin 2) : ℝ) ^ 2 *
      ∑ d : Fin 2 × Bool, (x d.1 - x (edgeWithLoops.rot d).1) ^ 2 :=
  dotProduct_self_le_sum_sub_sq _ edgeWithLoops_reachable x hx

/-- The walk-parameter bounds for a connected graph with a loop at every vertex. -/
example : edgeWithLoops.walkLambda ^ 2 ≤
    1 - 1 / (Fintype.card Bool * Fintype.card (Fin 2) ^ 3) :=
  walkLambda_sq_le_of_reachable_of_loop _ edgeWithLoops_reachable edgeWithLoops_selfLoop

example : edgeWithLoops.walkLambda ≤
    1 - 1 / (8 * Fintype.card Bool * Fintype.card (Fin 2) ^ 3) :=
  walkLambda_le_of_reachable_of_loop _ edgeWithLoops_reachable edgeWithLoops_selfLoop

/-- Half of the labels at every vertex of this graph are self-loops. -/
theorem edgeWithLoops_half (v : Fin 2) :
    Fintype.card Bool ≤ 2 * Nat.card {i : Bool // (edgeWithLoops.rot (v, i)).1 = v} := by
  have : Nonempty {i : Bool // (edgeWithLoops.rot (v, i)).1 = v} := ⟨⟨false, rfl⟩⟩
  have h := Nat.card_pos (α := {i : Bool // (edgeWithLoops.rot (v, i)).1 = v})
  rw [Fintype.card_bool]
  omega

/-- The half-loops case of the spectral-gap theorem on this graph. -/
example : edgeWithLoops.walkLambda ≤
    1 - 1 / (2 * Fintype.card (Fin 2) ^ 2 * Fintype.card Bool ^ 2) :=
  (walkLambda_spectralGap_of_reachable _ edgeWithLoops_reachable).1 edgeWithLoops_half

end MathlibExtTest.Combinatorics.RotationMapConnectedGap
