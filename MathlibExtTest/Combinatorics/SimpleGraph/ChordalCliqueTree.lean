/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ChordalCliqueTree

open SimpleGraph SimpleGraph.CliqueTree Finset
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted

-- Three triangles on consecutive triples. The outer two overlap, but their intersection
-- is smaller than either neighboring intersection. Not every spanning tree of the clique
-- intersection graph is a clique tree.
private abbrev strip : SimpleGraph (Fin 5) :=
  fromRel fun a b => a.val + 2 ≥ b.val ∧ b.val + 2 ≥ a.val
private instance : DecidableRel strip.Adj := fun a b => inferInstanceAs
  (Decidable (a ≠ b ∧ ((a.val + 2 ≥ b.val ∧ b.val + 2 ≥ a.val) ∨
    (b.val + 2 ≥ a.val ∧ a.val + 2 ≥ b.val))))
private abbrev A : Finset (Fin 5) := {0, 1, 2}
private abbrev B : Finset (Fin 5) := {1, 2, 3}
private abbrev C : Finset (Fin 5) := {2, 3, 4}
example : bags strip = {A, B, C} := by decide +kernel
private abbrev leftBag : ↥(bags strip) := ⟨A, by decide +kernel⟩
private abbrev midBag : ↥(bags strip) := ⟨B, by decide +kernel⟩
private abbrev path (m : ↥(bags strip)) : SimpleGraph ↥(bags strip) := fromRel fun a _ => a = m
private instance (m : ↥(bags strip)) : DecidableRel (path m).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a = m ∨ b = m)))
example : weight (path midBag) Subtype.val = 4 ∧ weight (path leftBag) Subtype.val = 3 ∧
    bound (Subtype.val : ↥(bags strip) → Finset (Fin 5)) = 4 := by decide +kernel
private lemma works : Realizes strip (path midBag) := (check_spec ..).mp (by decide +kernel)
example : ¬Realizes strip (path leftBag) := by rw [← check_spec]; decide +kernel
example : strip.IsChordal := (characterization _).mpr ⟨_, works⟩
example : Minimal (IsSTVertexCut strip 0 3) ({1, 2} : Finset _) := by
  have k := edge_separator works (i := leftBag) (j := midBag) (by decide +kernel)
    (x := 0) (y := 3) (by decide +kernel) (by decide +kernel)
  exact (show leftBag.val ∩ midBag.val = {1, 2} by decide +kernel) ▸ k
-- Equal weights can give many valid trees. A claw has three maximal edge cliques,
-- all with the same common center, and exactly three clique-tree edge masks.
private abbrev claw : SimpleGraph (Fin 4) := fromRel fun a _ => a = 0
private instance : DecidableRel claw.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a = 0 ∨ b = 0)))
example : (certificates strip).card = 1 ∧ (certificates claw).card = 3 := by decide +kernel
-- The chordless square has four maximal edge cliques, and no tree can connect each
-- pair of cliques at its shared input vertex.
private abbrev square : SimpleGraph (Fin 4) := fromRel fun a b => (a.val + 1) % 4 = b.val
private instance : DecidableRel square.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)))
example : ¬square.IsChordal := by rw [← recognize_spec]; decide +kernel
-- For two isolated vertices, the only certificate uses one edge of weight zero.
example : recognize (⊥ : SimpleGraph (Fin 2)) = true ∧
    (certificates (⊥ : SimpleGraph (Fin 2))).card = 1 := by decide +kernel
example : (bags (⊥ : SimpleGraph (Fin 0))).card = 1 ∧
    recognize (⊥ : SimpleGraph (Fin 0)) = true := by decide +kernel

-- A certificate returned by the public checker supplies both its tree and its vertex subtrees.
example (x : Fin 5) : (path midBag).IsTree ∧
    ((path midBag).induce {i | x ∈ i.val}).Connected := ⟨works.1, works.2 x⟩

-- The bound exists even for noncovering bag families; an absent vertex adds zero, not −1.
example : bound (fun _ : Fin 2 => ({0} : Finset (Fin 2))) = 1 := by decide +kernel
