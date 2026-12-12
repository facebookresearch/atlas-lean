/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.GallaiEdmondsStructure
import Mathlib.Tactic.FinCases

open SimpleGraph MathlibExt.Combinatorics.Matching MathlibExt.Combinatorics.Matching.GallaiEdmonds

namespace GallaiEdmondsStructureTest

-- Triangle 0,1,2 and singleton 3 form D; vertex 4 sees both, and 5--6 forms C.
-- A maximum matching may attach 4 to the triangle or to the singleton.
private abbrev V := Fin 7
private def G : SimpleGraph V where
  Adj x y := s(x, y) ∈ ({s(0, 1), s(1, 2), s(2, 0), s(2, 4), s(3, 4), s(5, 6)} : Finset (Sym2 V))
  symm := ⟨fun x y h ↦ (Sym2.eq_swap (a := x) (b := y)) ▸ h⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∈ (_ : Finset _)))

private def edges (i : V) : Finset (Sym2 V) :=
  if i = 3 then {s(0, 1), s(2, 4), s(5, 6)}
  else {if i = 0 then s(1, 2) else if i = 1 then s(2, 0) else s(0, 1), s(3, 4), s(5, 6)}

private def witness (i : V) (hi : i < 4) : G.Subgraph where
  verts := {x | x ≠ i}
  Adj x y := s(x, y) ∈ edges i
  adj_sub := (by decide : ∀ j : V, j < 4 → ∀ x y, s(x, y) ∈ edges j → G.Adj x y) i hi _ _
  edge_vert := (by decide : ∀ j : V, j < 4 → ∀ x y, s(x, y) ∈ edges j → x ≠ j) i hi _ _
  symm := ⟨fun x y h ↦ (Sym2.eq_swap (a := x) (b := y)) ▸ h⟩

private theorem maximum (i : V) (hi : i < 4) : IsMaximumMatching G (witness i hi) := by
  let M := witness i hi
  have m : M.IsMatching := fun {x} hx ↦
    (by decide : ∀ j : V, j < 4 → ∀ v : V, v ≠ j →
      ∃ w, s(v, w) ∈ edges j ∧ ∀ z, s(v, z) ∈ edges j → z = w) i hi x hx
  have uncovered : M.vertsᶜ = {i} := by ext x; change ¬x ≠ i ↔ x = i; simp
  have n := matching_exposed_add G m
  rw [uncovered, Set.ncard_singleton, Nat.card_fin] at n
  refine ⟨m, fun P hp ↦ ?_⟩
  have bound := matching_exposed_add G hp
  rw [Nat.card_fin] at bound
  change P.edgeSet.ncard ≤ M.edgeSet.ncard; omega

private theorem size : matchingNum G = 3 := by
  have m := maximum 0 (by decide)
  have h := matching_exposed_add G m.1
  have ex : (witness 0 (by decide)).vertsᶜ = {0} := by ext x; change ¬x ≠ 0 ↔ x = 0; simp
  rw [ex, Set.ncard_singleton, Nat.card_fin, m.ncard_eq_matchingNum] at h; omega

private theorem D_test (i : V) : i ∈ gallaiD G ↔ i < 4 := by
  refine ⟨?_, fun hi ↦ ⟨witness i hi, maximum i hi, fun h ↦ h rfl⟩⟩
  rintro ⟨M, hm, free⟩; by_contra! large
  -- If 4, 5 or 6 were missed, its private leaf (or its sole neighbor) would also be missed.
  obtain ⟨j, ne, only⟩ := (by decide : ∀ v : V, 4 ≤ v → ∃ j, j ≠ v ∧ ∀ x, G.Adj j x → x = v) i large
  have other : j ∉ M.verts := by
    intro hj; obtain ⟨x, h, _⟩ := hm.1 hj
    exact free (only x (M.adj_sub h) ▸ h.snd_mem)
  have count := matching_exposed_add G hm.1
  rw [hm.ncard_eq_matchingNum, size, Nat.card_fin] at count
  have two := (Set.one_lt_ncard_iff (s := M.vertsᶜ)).mpr ⟨j, i, other, free, ne⟩
  omega

private theorem A_test (i : V) : i ∈ gallaiA G ↔ i = 4 := by
  rw [mem_gallaiA]; simp only [D_test]; fin_cases i <;> decide

private theorem d_two : Nat.card (gallaiGraphD G).ConnectedComponent = 2 := by
  have acard : (gallaiA G).ncard = 1 := Set.ncard_eq_one.mpr ⟨4, Set.ext A_test⟩
  have count := (gallaiEdmonds_canonical_witness G).2.1
  rw [size, Nat.card_fin, acard] at count; omega

example : IsGallaiEdmondsDecomp G ∧ (gallaiA G = {4}) ∧ gallaiC G = {5, 6} := by
  refine ⟨isGallaiEdmondsDecomp G, Set.ext A_test, Set.ext ?_⟩
  intro v; rw [mem_gallaiC, D_test, A_test]; fin_cases v <;> decide

-- Here the strict surplus bound is sharp: the one vertex in A meets exactly two D-components.
example : {c : (gallaiGraphD G).ConnectedComponent | ∃ a ∈ ({4} : Set V),
    ∃ (d : V) (hd : d ∈ gallaiD G), G.Adj a d ∧ gallaiCompOf G d hd = c}.ncard = 2 := by
  let C := {c : (gallaiGraphD G).ConnectedComponent | ∃ a ∈ ({4} : Set V),
    ∃ (d : V) (hd : d ∈ gallaiD G), G.Adj a d ∧ gallaiCompOf G d hd = c}
  have lower := gallaiEdmonds_strict_surplus G {4} (Set.singleton_subset_iff.mpr ((A_test 4).mpr rfl))
    (Set.singleton_nonempty _)
  rw [Set.ncard_singleton] at lower
  have upper := Set.ncard_le_ncard (Set.subset_univ C)
  rw [Set.ncard_univ, d_two] at upper
  exact le_antisymm upper lower

-- When 3 is missed, 4 is attached to the triangle at 2. Those two components cannot coincide.
example : gallaiCompOf G 2 ((D_test 2).mpr (by decide)) ≠
    gallaiCompOf G 3 ((D_test 3).mpr (by decide)) := by
  let M := witness 3 (by decide)
  have hm := maximum 3 (by decide)
  obtain ⟨_, _, f, adj, e, used, missed⟩ := gallaiEdmonds_maximum_matchings G M hm
  let a : gallaiA G := ⟨4, (A_test 4).mpr rfl⟩
  let x : ↥(M.vertsᶜ : Set V) := ⟨3, fun h ↦ h rfl⟩
  have partner : (f a).val = 2 := hm.1.eq_of_adj_left (adj a) (by change s(4, 2) ∈ edges 3; decide)
  intro eq
  have cl : e (.inl a) = e (.inr x) := by rw [used, missed]; simpa only [partner] using eq
  cases e.injective cl

-- The triangle's vertex 2 is matched in the whole graph but missed by the restriction to its
-- D-component. A near-perfect restriction must not be confused with a globally missed vertex.
example : let M := witness 3 (by decide)
    let d : ((⊤ : G.Subgraph).deleteVerts (gallaiD G)ᶜ).verts :=
      ⟨2, by simp [(D_test 2).mpr (by decide)]⟩
    let c := (gallaiGraphD G).connectedComponentMk d
    let x : c.supp := ⟨d, rfl⟩
    (2 : V) ∈ M.verts ∧ ∃ P : c.toSimpleGraph.Subgraph, P.IsMatching ∧ x ∉ P.verts ∧
      ∀ z, z ∉ P.verts → z = x := by
  intro M d c x
  have hm := maximum 3 (by decide)
  obtain ⟨_, P, hp, unique, adj⟩ := (gallaiEdmonds_maximum_matchings G M hm).2.1 c
  have missing : x ∉ P.verts := by
    intro present; obtain ⟨y, edge, _⟩ := hp present
    have ey : y.val.val = 4 := hm.1.eq_of_adj_left ((adj x y).mp edge)
      (by change s(2, 4) ∈ edges 3; decide)
    have hd : y.val.val ∈ gallaiD G := by simpa using y.val.property
    have lt := (D_test _).mp hd; rw [ey] at lt; exact (lt_irrefl _ lt)
  exact ⟨by change (2 : V) ≠ 3; decide, P, hp, missing, fun _ hz ↦ unique.unique hz missing⟩

example : MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency G {4} = 1 := by
  have eq : gallaiA G = {4} := Set.ext A_test
  have odd := (gallaiEdmonds_canonical_witness G).1
  rw [eq, d_two] at odd
  unfold MathlibExt.GraphTheory.TutteDeficiencyWanted.vertexSetDeficiency
  rw [odd, Set.ncard_singleton]; decide

-- The empty graph is allowed: A and the D-component set are empty and the number of missed
-- vertices is zero. No nonemptiness assumption is needed for the structure theorem.
example : IsGallaiEdmondsDecomp (⊥ : SimpleGraph (Fin 0)) := isGallaiEdmondsDecomp _

end GallaiEdmondsStructureTest
