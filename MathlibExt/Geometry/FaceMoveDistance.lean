/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.Faces
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Face-move distance

The `m`-move graph of a polytope has the same extreme-point vertices as its ordinary graph and
joins distinct vertices lying on a common face of dimension at most `m`. This module defines
`faceMoveGraph` and proves that if the ordinary vertex graph is connected and `1 ≤ m`, then the
`m`-move graph is connected and its shortest-walk distances are at most those of the ordinary
graph.

Source: the mathlib Community, *mathlib4*, `SimpleGraph.edist_anti`,
`SimpleGraph.edist_ne_top_iff_reachable`, and `SimpleGraph.Reachable.dist_anti` in
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean.
-/

@[expose] public section

open MathlibExt.Geometry.Polytope

namespace MathlibExt.Geometry.Polytope.FaceMoveDistanceWanted

/-- The `m`-move graph of `conv s` has the same extreme-point vertices as `graph s`.
Distinct vertices are adjacent exactly when they lie on a common face whose affine dimension
is at most `m`. -/
def faceMoveGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (m : ℤ) :
    SimpleGraph ((convexHull ℝ (s : Set E)).extremePoints ℝ) where
  Adj u v := u ≠ v ∧ ∃ F ∈ faces s, (u : E) ∈ F ∧ (v : E) ∈ F ∧
    (Module.finrank ℝ (affineSpan ℝ F).direction : ℤ) ≤ m
  symm := ⟨fun u v h => by
    rcases h with ⟨huv, F, hF, hu, hv, hdim⟩
    exact ⟨huv.symm, F, hF, hv, hu, hdim⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

private theorem graph_le_faceMoveGraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) (m : ℤ) (hm : 1 ≤ m) : graph s ≤ faceMoveGraph s m := by
  intro u v h
  obtain ⟨hne, hexp⟩ := h
  refine ⟨hne, segment ℝ (u : E) (v : E), hexp, left_mem_segment ℝ _ _,
    right_mem_segment ℝ _ _, ?_⟩
  have hspan : vectorSpan ℝ (segment ℝ (u : E) (v : E)) = ℝ ∙ ((v : E) -ᵥ (u : E)) :=
    vectorSpan_segment
  have hdir : (affineSpan ℝ (segment ℝ (u : E) (v : E))).direction =
      ℝ ∙ ((v : E) -ᵥ (u : E)) := by
    rw [direction_affineSpan, hspan]
  have hle : Module.finrank ℝ (ℝ ∙ ((v : E) -ᵥ (u : E))) ≤ 1 := by
    have h := finrank_span_le_ncard (R := ℝ) ({((v : E) -ᵥ (u : E))} : Set E)
      (Set.finite_singleton _)
    simpa [Set.ncard_singleton] using h
  rw [hdir]
  calc ((Module.finrank ℝ (ℝ ∙ ((v : E) -ᵥ (u : E))) : ℕ) : ℤ) ≤ 1 := by
        exact_mod_cast hle
    _ ≤ m := hm

/-- **Comparing face-move and ordinary graph distances.** If the ordinary vertex graph of
`conv s` is connected and the integer `m` satisfies `1 ≤ m`, then its `m`-move graph is
connected and its shortest-walk distances are at most those of the ordinary graph.
Here `SimpleGraph.Connected` includes nonemptiness, and `SimpleGraph.dist` measures the lengths
of shortest walks on connected graphs. Source: the mathlib Community, *mathlib4*,
`SimpleGraph.edist_anti`, `SimpleGraph.edist_ne_top_iff_reachable`, and
`SimpleGraph.Reachable.dist_anti` in
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Metric.lean. -/
public theorem face_move_connected_and_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset E) (hconn : (graph s).Connected) (m : ℤ) (hm : 1 ≤ m) :
    (faceMoveGraph s m).Connected ∧
      ∀ u v : (convexHull ℝ (s : Set E)).extremePoints ℝ,
        (faceMoveGraph s m).dist u v ≤ (graph s).dist u v := by
  have hle : graph s ≤ faceMoveGraph s m := graph_le_faceMoveGraph s m hm
  refine ⟨SimpleGraph.Connected.mono hle hconn, fun u v => ?_⟩
  exact SimpleGraph.Reachable.dist_anti hle (hconn u v)

end MathlibExt.Geometry.Polytope.FaceMoveDistanceWanted
