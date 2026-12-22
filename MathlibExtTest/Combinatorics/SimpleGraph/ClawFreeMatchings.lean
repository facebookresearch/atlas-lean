/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ClawFreeMatchings
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

namespace ClawFreeMatchingsTest
open SimpleGraph SimpleGraph.ClawFreeMatchings Finset

-- The net: a triangle with a separate pendant at each triangle vertex.
private def es : Finset (Fin 6 × Fin 6) := {(0, 1), (1, 2), (2, 0), (0, 3), (1, 4), (2, 5)}
private def net := SimpleGraph.fromRel (fun x y => (x, y) ∈ es)
private instance : DecidableRel net.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ es ∨ (y, x) ∈ es)))
private abbrev inventory : List (Fin 6) := [0, 1, 2, 3, 4, 5]
private def logNet := run net inventory 6 univ
private theorem net_free : net.IsClawFree := by unfold SimpleGraph.IsClawFree; decide +kernel
private theorem net_replay : Replay net univ logNet.1 ∅ :=
  (check_iff net).mp (by decide +kernel)
example : logNet.2 = ∅ ∧ selected logNet.1 = {s(0, 3), s(1, 4), s(2, 5)} := by decide +kernel
example : ∃ M : net.Subgraph, M.IsPerfectMatching ∧
    M.edgeSet = (↑({s(0, 3), s(1, 4), s(2, 5)} : Finset (Sym2 (Fin 6))) : Set _) := by
  obtain ⟨_, _, _, M, hm, vs, edges⟩ := replay_matching net net_replay
  refine ⟨M, ⟨hm, fun v => ?_⟩, edges.trans ?_⟩
  · rw [vs]; simp
  · rw [show selected logNet.1 = {s(0, 3), s(1, 4), s(2, 5)} by decide +kernel]

private theorem net_connected : net.Connected := by
  apply net.connected_iff_exists_forall_reachable.mpr ⟨0, ?_⟩
  have e₁ : net.Adj 0 1 := by decide +kernel
  have e₂ : net.Adj 0 2 := by decide +kernel
  intro x; fin_cases x
  · exact .refl _
  · exact e₁.reachable
  · exact e₂.reachable
  · exact (show net.Adj 0 3 by decide +kernel).reachable
  · exact e₁.reachable.trans (show net.Adj 1 4 by decide +kernel).reachable
  · exact e₂.reachable.trans (show net.Adj 2 5 by decide +kernel).reachable
example : ∃ M : net.Subgraph, M.IsPerfectMatching ∧ M.Adj 5 2 := by
  apply blocked_edge_extends net (q := ⟨5, 2, [0, 1]⟩) net_free net_connected
  · decide +kernel
  · unfold PathOn Tip.path; decide +kernel
  · unfold Blocked; decide +kernel

-- Each of three leaves would need to be an endpoint of a spanning path.
private lemma endpoint {V : Type*} {G : SimpleGraph V} {a b : V}
    (only : ∀ u, G.Adj a u → u = b) {l : List V} (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (mem : a ∈ l) : l.head? = some a ∨ l.getLast? = some a := by
  induction l with
  | nil => simp at mem
  | cons x l ih =>
    rcases List.mem_cons.mp mem with rfl | am
    · exact Or.inl rfl
    · have h := ih nd.of_cons ch.tail am
      cases l with
      | nil => simp at am
      | cons y t =>
        rcases h with hy | last
        · obtain rfl := Option.some.inj hy; cases t with
          | nil => exact Or.inr rfl
          | cons z t =>
            have xy := (List.isChain_cons_cons.mp ch).1
            have yz := (List.isChain_cons_cons.mp ch.tail).1
            have eq := (only x xy.symm).trans (only z yz).symm
            exact (nd.notMem (by simp [eq])).elim
        · exact Or.inr (by simpa using last)
example : ¬∃ (v w : Fin 6) (p : net.Walk v w), p.IsHamiltonian := by
  rintro ⟨v, w, p, h⟩
  have leaf (a b : Fin 6) (one : ∀ u, net.Adj a u → u = b) :=
    endpoint one h.isPath.support_nodup p.isChain_adj_support (h.mem_support a)
  have h₃ := leaf 3 0 (by decide +kernel)
  have h₄ := leaf 4 1 (by decide +kernel)
  have h₅ := leaf 5 2 (by decide +kernel)
  rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄ <;> rcases h₅ with h₅ | h₅ <;> grind

-- On the paw, 0--1--2 cannot end-extend from 2. Swap 1,2 and use 1--3.
private def ep : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 0), (1, 3)}
private def paw := SimpleGraph.fromRel (fun x y => (x, y) ∈ ep)
private instance : DecidableRel paw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ ep ∨ (y, x) ∈ ep)))
private abbrev p : Tip (Fin 4) := ⟨2, 1, [0]⟩
private abbrev labs : List (Fin 4) := [0, 1, 2, 3]
example : ¬paw.Adj 2 3 ∧ next? paw labs univ p = some 3 ∧
    (grow paw labs univ 4 p).path = [3, 1, 2, 0] := by decide +kernel
example : check paw ∅ [p, ⟨3, 0, []⟩] univ = false := by decide +kernel
example : (run paw labs 4 ({0, 1, 2} : Finset (Fin 4))).2.card = 1 := by decide +kernel
private instance : DecidableRel (starGraph (0 : Fin 4)).Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (x = 0 ∨ y = 0)))
example : ¬(starGraph (0 : Fin 4)).IsClawFree := by unfold SimpleGraph.IsClawFree; decide +kernel
example : ¬∃ M : (starGraph (0 : Fin 4)).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, perf⟩; have all := Subgraph.isPerfectMatching_iff.mp perf
  have center (i : Fin 4) (ne : i ≠ 0) : M.Adj 0 i := by
    obtain ⟨w, edge, _⟩ := all i; have eq := (starGraph_adj.mp (M.adj_sub edge)).2.resolve_left ne
    subst w; exact edge.symm
  have eq := perf.1.eq_of_adj_left (center 1 (by decide)) (center 2 (by decide))
  exact (by decide : (1 : Fin 4) ≠ 2) eq


-- Two disjoint triangles have even total order but deficiency two, not zero.
-- This distinguishes connectivity from the parity of the whole graph.
private def side (v : Fin 6) : Bool := decide (v.val < 3)
private def triangles : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ side x = side y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance : DecidableRel triangles.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ side x = side y))
private theorem two_free : triangles.IsClawFree := by unfold SimpleGraph.IsClawFree; decide +kernel
private theorem blocks (x y : Fin 6) : triangles.connectedComponentMk x =
    triangles.connectedComponentMk y ↔ side x = side y := by
  rw [ConnectedComponent.eq]; constructor
  · rintro ⟨p⟩; induction p with
    | nil => rfl
    | cons ed p ih => exact ed.2.trans ih
  · intro eq; by_cases same : x = y
    · subst y; exact .refl _
    · exact (show triangles.Adj x y from ⟨same, eq⟩).reachable
private theorem tripleSize (v : Fin 6) : (triangles.connectedComponentMk v).supp.ncard = 3 := by
  have eq : (triangles.connectedComponentMk v).supp =
      (↑(univ.filter (fun x : Fin 6 => side x = side v)) : Set (Fin 6)) := by
    ext x; simp only [ConnectedComponent.mem_supp_iff, mem_coe, mem_filter, mem_univ, true_and]
    exact blocks x v
  rw [eq, Set.ncard_coe_finset]; clear eq; revert v; decide +kernel
private theorem twoOdd : triangles.oddComponents.ncard = 2 := by
  let c := triangles.connectedComponentMk
  have eq : triangles.oddComponents = {c 0, c 3} := by
    ext t; refine t.ind ?_; intro v
    change Odd (c v).supp.ncard ↔ c v = c 0 ∨ c v = c 3
    rw [tripleSize, blocks, blocks]; revert v; decide +kernel
  rw [eq, Set.ncard_pair (fun h => (by decide : side 0 ≠ side 3) ((blocks 0 3).mp h))]
example : MathlibExt.Combinatorics.Matching.GallaiEdmonds.matchingDeficiency triangles = 2 :=
  (deficiency triangles two_free).trans twoOdd
example : ¬∃ M : triangles.Subgraph, M.IsPerfectMatching := by
  intro h; have e := (perfect_iff triangles two_free).mp h (triangles.connectedComponentMk 0)
  rw [tripleSize] at e; exact (by decide : ¬Even 3) e

end ClawFreeMatchingsTest
