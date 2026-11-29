/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the weighted dart Laplacian
-/

namespace EndpointMapMultigraphWeightedDartLaplacianTest

open EndpointMapMultigraph Matrix SimpleGraph

#check @laplacian_dart_apply
#check @laplacian_dart_eq_diagonal_sub
#check @posSemidef_laplacian_dart
#check @laplacian_dart_mulVec_eq_zero_iff
#check @rank_laplacian_dart_add_card_connectedComponent
#check @ker_mulVecLin_laplacian_dart

/-- Components of the edgeless graph are its vertices. -/
private theorem natCard_connectedComponent_bot {V : Type*} :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V :=
  (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun _ _ h => reachable_bot.1 (ConnectedComponent.exact h),
      fun c => c.ind fun v => ⟨v, rfl⟩⟩)).symm

/-- `G_+ = G` when every edge of `G` has positive weight. -/
example {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    G.deleteEdges {e | w e ≤ 0} = G :=
  deleteEdges_eq_self.2 (Set.disjoint_left.2 fun e he he' => not_le.2 (hw e he) he')

/-- (a) `K₂` with one weight-`0` edge: `L = 0`. -/
example : laplacian (fun d : (⊤ : SimpleGraph (Fin 2)).Dart => d.fst) (fun d => d.snd)
    (fun d => (0 : Sym2 (Fin 2) → ℝ) d.edge / 2) = 0 := by
  rw [laplacian_dart_eq_diagonal_sub]
  ext i j
  simp

/-- (a) ... `G_+` has two components, so the rank is `0` and the nullity `2`. -/
example : Nat.card ((⊤ : SimpleGraph (Fin 2)).deleteEdges
      {e | (0 : Sym2 (Fin 2) → ℝ) e ≤ 0}).ConnectedComponent = 2 ∧
    (laplacian (fun d : (⊤ : SimpleGraph (Fin 2)).Dart => d.fst) (fun d => d.snd)
      (fun d => (0 : Sym2 (Fin 2) → ℝ) d.edge / 2)).rank = 0 := by
  have hbot : (⊤ : SimpleGraph (Fin 2)).deleteEdges {e | (0 : Sym2 (Fin 2) → ℝ) e ≤ 0} = ⊥ := by
    ext u v
    simp
  have hc : Nat.card ((⊤ : SimpleGraph (Fin 2)).deleteEdges
      {e | (0 : Sym2 (Fin 2) → ℝ) e ≤ 0}).ConnectedComponent = 2 := by
    rw [hbot, natCard_connectedComponent_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := rank_laplacian_dart_add_card_connectedComponent (⊤ : SimpleGraph (Fin 2))
    (w := 0) (fun _ _ => le_rfl)
  rw [hc, Fintype.card_fin] at h
  exact ⟨hc, by omega⟩

/-- (c) The `0/1` edge indicator recovers Mathlib's `lapMatrix`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
      (fun d => (fun e => if e ∈ G.edgeSet then (1 : ℝ) else 0) d.edge / 2) = G.lapMatrix ℝ := by
  rw [← laplacian_dart_eq_lapMatrix]
  congr 1
  funext d
  simp [d.edge_mem]

/-- (d) Empty vertex type: rank `0` and no components, with no nonemptiness hypothesis. -/
example (G : SimpleGraph Empty) [DecidableRel G.Adj] (w : Sym2 Empty → ℝ) :
    (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2)).rank = 0 ∧
      Nat.card (G.deleteEdges {e | w e ≤ 0}).ConnectedComponent = 0 := by
  have h := rank_laplacian_dart_add_card_connectedComponent G (w := w)
    (fun e _ => Sym2.inductionOn e fun a _ => a.elim)
  rw [Fintype.card_eq_zero] at h
  omega

/-- (g) One edge of weight `-1`: the quadratic form at `(1, -1)` is `-4`, so the
nonnegativity hypothesis of positive semidefiniteness cannot be dropped. -/
example : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (laplacian (fun d : (⊤ : SimpleGraph (Fin 2)).Dart => d.fst)
    (fun d => d.snd) (fun d => (fun _ => (-1 : ℝ)) d.edge / 2) *ᵥ ![1, -1]) = -4 := by
  rw [laplacian_dart_eq_diagonal_sub (⊤ : SimpleGraph (Fin 2)) (fun _ => (-1 : ℝ))]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
  norm_num

end EndpointMapMultigraphWeightedDartLaplacianTest
