/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.EdwardsErdosCut
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Finset SimpleGraph

-- Two triangles sharing vertex 0. This is connected but not a clique, and it
-- attains the Edwards–Erdős bound: m/2 + (n-1)/4 = 3+1 = 4.
private abbrev bow := fromRel (fun u v : Fin 5 => u = 0 ∨ (u ≤ 2 ↔ v ≤ 2))

private lemma bow_conn : bow.Connected := by
  apply bow.connected_iff_exists_forall_reachable.mpr; refine ⟨0, fun v => ?_⟩
  by_cases h : (0 : Fin 5) = v
  · exact h ▸ Reachable.rfl
  · exact (fromRel_adj .. |>.mpr ⟨h, .inl (.inl rfl)⟩ : bow.Adj 0 v).reachable

example : (∃ A : Finset (Fin 5), (bow.interedges A Aᶜ).card = 4) ∧
    ∀ A : Finset (Fin 5), (bow.interedges A Aᶜ).card ≤ 4 := by
  have upper : ∀ A : Finset (Fin 5), (bow.interedges A Aᶜ).card ≤ 4 := by decide +kernel
  obtain ⟨A, h⟩ := bow_conn.exists_edwards_erdos_cut
  have edges : bow.edgeFinset.card = 6 := by decide +kernel
  rw [edges, Fintype.card_fin] at h
  exact ⟨⟨A, by have := upper A; omega⟩, upper⟩

-- Disjoint triangles 012 and 345 plus isolated vertex 6. Counting only the two
-- nontrivial components would spuriously demand five edges, which no cut can provide.
private def part (v : Fin 7) : Fin 3 := if v < 3 then 0 else if v < 6 then 1 else 2
private abbrev splitTriangles := fromRel (fun u v : Fin 7 => part u = part v)
private def rep : Fin 3 → Fin 7 := ![0, 3, 6]

private lemma walkPart {x y : Fin 7} (p : splitTriangles.Walk x y) : part x = part y := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    have same := (fromRel_adj .. |>.mp h).2
    exact (same.elim id Eq.symm).trans ih

private lemma three_components : Nat.card splitTriangles.ConnectedComponent = 3 := by
  let equiv : splitTriangles.ConnectedComponent ≃ Fin 3 := {
    toFun := ConnectedComponent.lift part (fun _ _ p _ => walkPart p)
    invFun := fun i => splitTriangles.connectedComponentMk (rep i)
    right_inv := fun i => (by decide : ∀ i, part (rep i) = i) i
    left_inv := fun c => by
      induction c using ConnectedComponent.ind with
      | h v =>
        change splitTriangles.connectedComponentMk (rep (part v)) = _
        apply ConnectedComponent.sound
        obtain eq | adj := (by decide +kernel : ∀ x, rep (part x) = x ∨
          splitTriangles.Adj (rep (part x)) x) v
        · rw [eq]
        · exact adj.reachable }
  exact (Nat.card_congr equiv).trans (Nat.card_fin _)

example : (∃ A : Finset (Fin 7), (splitTriangles.interedges A Aᶜ).card = 4) ∧
    ¬∃ A : Finset (Fin 7), 2 * splitTriangles.edgeFinset.card + 7 ≤
      4 * (splitTriangles.interedges A Aᶜ).card + 2 := by
  have edges : splitTriangles.edgeFinset.card = 6 := by decide +kernel
  have upper : ∀ A : Finset (Fin 7), (splitTriangles.interedges A Aᶜ).card ≤ 4 := by decide +kernel
  obtain ⟨A, h⟩ := splitTriangles.exists_edwards_erdos_cut_components
  rw [three_components, edges, Fintype.card_fin] at h
  refine ⟨⟨A, by have := upper A; omega⟩, ?_⟩
  rintro ⟨B, bad⟩; rw [edges] at bad; have := upper B; omega

-- For K₇ the bound is exactly 12; the 3-versus-4 cuts are all the optimizers.
example : let K := (⊤ : SimpleGraph (Fin 7))
    (∃ A : Finset (Fin 7), (K.interedges A Aᶜ).card = 12) ∧
    ∀ A : Finset (Fin 7), (K.interedges A Aᶜ).card = 12 ↔ A.card = 3 ∨ A.card = 4 := by
  obtain ⟨existsCut, _, all⟩ := edwards_erdos_odd_clique (V := Fin 7) 3 (by decide)
  exact ⟨existsCut, fun A => (all A).2⟩

-- The edge-only version at ten edges gives six, even if one knows nothing about
-- the number of vertices or components.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : G.edgeFinset.card = 10) : ∃ A : Finset V, 6 ≤ (G.interedges A Aᶜ).card := by
  obtain ⟨A, h⟩ := G.exists_edwards_cut_sqrt
  have sq : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [m] at h; norm_num [sq] at h; exact ⟨A, by exact_mod_cast h⟩

-- No decidable adjacency or vertex enumeration is needed for the bipartite-subgraph forms.
example {V : Type*} [Finite V] (G : SimpleGraph V) (m : G.edgeSet.ncard = 10) :
    ∃ H ≤ G, H.IsBipartite ∧ 6 ≤ H.edgeSet.ncard := by
  obtain ⟨H, sub, bip, bound⟩ := G.exists_bipartite_edwards_sqrt
  have sq : Real.sqrt 81 = 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [m] at bound
  norm_num [sq] at bound
  exact ⟨H, sub, bip, by exact_mod_cast bound⟩

-- On the empty host, the vertex and component corrections both vanish.
example (G : SimpleGraph (Fin 0)) : Nat.card G.ConnectedComponent = 0 ∧
    ∃ H ≤ G, H.IsBipartite ∧ 2 * G.edgeSet.ncard ≤ 4 * H.edgeSet.ncard := by
  have : IsEmpty G.ConnectedComponent := ⟨fun c ↦ by obtain ⟨x, _⟩ := c.exists_rep; exact x.elim0⟩
  have zero := Nat.card_of_isEmpty (α := G.ConnectedComponent)
  obtain ⟨H, sub, bip, bound⟩ := G.exists_bipartite_edwards_erdos_components
  exact ⟨zero, H, sub, bip, by simpa [zero] using bound⟩
