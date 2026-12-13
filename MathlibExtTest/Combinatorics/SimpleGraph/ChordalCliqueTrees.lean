/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ChordalCliqueTrees

open SimpleGraph SimpleGraph.CliqueTree Finset

-- K₄ with 2--3 missing. The two maximal cliques overlap in {0,1}.
private abbrev drel (u v : Fin 4) := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
private def diamond : SimpleGraph (Fin 4) where
  Adj := drel
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
private instance : DecidableRel diamond.Adj := fun u v => inferInstanceAs (Decidable (drel u v))
private abbrev db (x : Fin 4) := ({0, 1, x} : Finset (Fin 4))
private def L : bags diamond := ⟨db 2, by decide +kernel⟩
private def R : bags diamond := ⟨db 3, by decide +kernel⟩
private def diamondEdge : Finset (Sym2 ↥(bags diamond)) := {s(L, R)}
example : bags diamond = {db 2, db 3} := by decide +kernel
example : score diamond diamondEdge = 2 ∧ mass diamond = 6 := by decide +kernel
private theorem good : IsCliqueTree diamond (candidate diamond diamondEdge) :=
  ((check_iff diamond _).mp (by decide +kernel : check diamond diamondEdge = true)).2
example : diamond.IsChordal := (chordal_iff diamond).mpr ⟨_, good⟩
example : (solutions diamond).card = 1 := by decide +kernel
-- Neither separator vertex by itself suffices, but deleting both disconnects 2 and 3.
example (S : Finset (Fin 4)) (h : S ⊆ L.val ∩ R.val) :
    (diamond.induce (S : Set (Fin 4))ᶜ).Reachable
      ⟨2, fun m => (by decide +kernel : (2 : Fin 4) ∉ L.val ∩ R.val) (h m)⟩
      ⟨3, fun m => (by decide +kernel : (3 : Fin 4) ∉ L.val ∩ R.val) (h m)⟩ ↔ S ≠ L.val ∩ R.val :=
  separator_minimal diamond good (K := L) (L := R)
    (show (candidate diamond diamondEdge).Adj L R from
      ⟨(show s(L, R) ∈ diamondEdge by decide +kernel), by decide +kernel⟩)
    (x := 2) (y := 3) (by decide +kernel) (by decide +kernel) S h

-- The chordless four-cycle has no clique tree at all. Its maximal cliques are its
-- four edges, not a larger bag artificially introduced to enforce running intersection.
private def square : SimpleGraph (Fin 4) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩
private instance : DecidableRel square.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))
example : (bags square).card = 4 := by decide +kernel
example : bestScore square = 3 ∧ mass square = 8 := by decide +kernel
example : ¬square.IsChordal := by
  rw [← solutions_iff, show solutions square = ∅ by decide +kernel]; simp

-- Three maximal bags of P₄: the path through the middle bag has weight two.
-- A tree using the disjoint end bags is still connected and acyclic but has weight one.
private def line : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩
private instance : DecidableRel line.Adj := fun u v => inferInstanceAs
  (Decidable (u.val + 1 = v.val ∨ v.val + 1 = u.val))
private def A : bags line := ⟨{0, 1}, by decide +kernel⟩
private def B : bags line := ⟨{1, 2}, by decide +kernel⟩
private def C : bags line := ⟨{2, 3}, by decide +kernel⟩
private def best : Finset (Sym2 ↥(bags line)) := {s(A, B), s(B, C)}
private def subopt : Finset (Sym2 ↥(bags line)) := {s(A, C), s(A, B)}
example : check line best = true ∧ score line best = 2 ∧ treeCheck line subopt = true ∧
    score line subopt = 1 ∧ check line subopt = false := by decide +kernel

-- At a cut vertex there can be genuine maximum-weight ties. Three triangles sharing
-- the centre (and no other vertices) have three different clique trees on the same bags.
private abbrev sr (u v : Fin 7) := u ≠ v ∧
  (u = 0 ∨ v = 0 ∨ (u.val - 1) / 2 = (v.val - 1) / 2)
private def star : SimpleGraph (Fin 7) where
  Adj := sr
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
private instance : DecidableRel star.Adj := fun u v => inferInstanceAs (Decidable (sr u v))
example : (solutions star).card = 3 ∧ bestScore star = 2 := by decide +kernel
example : (solutions (⊥ : SimpleGraph (Fin 0))).card = 1 := by decide +kernel

-- Maximal by inclusion is not maximum by size: the pendant edge is itself a
-- maximal bag and cannot be omitted in favour of the triangle alone.
private abbrev pr (u v : Fin 4) := u ≠ v ∧
  ((u.val < 3 ∧ v.val < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
private def paw : SimpleGraph (Fin 4) where
  Adj := pr
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
private instance : DecidableRel paw.Adj := fun u v => inferInstanceAs (Decidable (pr u v))
example : bags paw = {{0, 1, 2}, {2, 3}} ∧ bestScore paw = 1 := by decide +kernel

-- Disconnected components may be joined by a zero intersection in the complete bag graph.
example : (solutions (⊥ : SimpleGraph (Fin 2))).card = 1 ∧
    bestScore (⊥ : SimpleGraph (Fin 2)) = 0 := by decide +kernel

-- A spanning tree on the right bags does not suffice for path intersections or
-- separators. In the failed P₄ tree the path B–A–C leaves out vertex 2 at A;
-- A and C are adjacent despite having empty intersection, and 0 reaches 3.
example : treeCheck line subopt = true ∧ check line subopt = false ∧ s(A, C) ∈ subopt ∧
    s(B, A) ∈ subopt ∧ (2 : Fin 4) ∈ B.val ∩ C.val ∧ (2 : Fin 4) ∉ A.val ∧
    A.val ∩ C.val = ∅ := by decide +kernel
example : line.Reachable (0 : Fin 4) 3 :=
  (show line.Adj 0 1 by decide).reachable.trans
    ((show line.Adj 1 2 by decide).reachable.trans (show line.Adj 2 3 by decide).reachable)

-- A malformed certificate can pass the numerical equality alone: a loop on
-- the first size-two bag supplies weight two without supplying a tree edge.
example : let F : Finset (Sym2 ↥(bags line)) := {s(A, A)}
    score line F + 4 = mass line ∧ treeCheck line F = false ∧ check line F = false := by
  decide +kernel
