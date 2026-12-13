/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CliqueSeparatorAtoms

namespace CliqueSeparatorAtomsTest
open SimpleGraph SimpleGraph.CliqueSeparatorAtoms Finset

-- Two chordless four-cycles sharing exactly edge 0--1. The two atoms are not
-- cliques; moreover neither component outside the separator has one vertex
-- individually adjacent to both separator vertices.
private def es : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 0)}
private def ringPair := SimpleGraph.fromRel (fun x y => (x, y) ∈ es)
private instance : DecidableRel ringPair.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ es ∨ (y, x) ∈ es)))
private abbrev p : Finset (Fin 6) := {0, 1, 2, 3}
private abbrev q : Finset (Fin 6) := {0, 1, 4, 5}
private theorem divide : Split ringPair univ p q := by decide +kernel
private theorem doneP : Terminal ringPair p := by decide +kernel
private theorem doneQ : Terminal ringPair q := by decide +kernel
private theorem deriv : Decomposes ringPair univ ({p, q} : Finset _) := by
  have t := Decomposes.branch divide (Decomposes.leaf doneP) (Decomposes.leaf doneQ)
  simpa using t
example : atoms ringPair univ = {p, q} :=
  (prune_eq ringPair deriv).symm.trans (by decide +kernel)
example : ¬ringPair.IsClique (p : Set (Fin 6)) ∧ ¬ringPair.IsClique (q : Set (Fin 6)) := by
  decide +kernel
example : p ∩ q = {0, 1} ∧ ¬∃ v ∈ p \ q, ringPair.Adj v 0 ∧ ringPair.Adj v 1 := by
  decide +kernel
example : checkMinimal ringPair univ {0, 1} 2 4 = true := by decide +kernel
example : MinimalRun ringPair univ ({p} ∪ {q}) :=
  .branch (a := 2) (b := 4) divide (by decide) (by decide)
    ((checkMinimal_iff ringPair).mp (by decide +kernel)) (.leaf doneP) (.leaf doneQ)
-- The equality across this edge is pointwise after swapping the right palette.
private def paint (x : Fin 6) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
private def paintP : (ringPair.induce (p : Set (Fin 6))).Coloring (Fin 2) :=
  Coloring.mk (fun x => paint x.val) (by decide +kernel)
private def paintQ : (ringPair.induce (q : Set (Fin 6))).Coloring (Fin 2) :=
  Coloring.mk (fun x => Equiv.swap 0 1 (paint x.val)) (by decide +kernel)
example : paintP ⟨0, by decide⟩ ≠ paintQ ⟨0, by decide⟩ ∧
    (ringPair.induce (↑(univ : Finset (Fin 6)) : Set (Fin 6))).Colorable 2 := by
  obtain ⟨_, f, _⟩ := glue ringPair divide paintP paintQ
  exact ⟨by decide +kernel, ⟨f⟩⟩

-- Triangle 1--2--3 with the pendant edge 0--1. A nonminimal split on {1,2}
-- produces an extra terminal edge {1,2} inside the triangle. A split on {1}
-- has no such leaf. Both derivations recover the same labeled atoms.
private def es₂ : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3), (1, 3)}
private def paw := SimpleGraph.fromRel (fun x y => (x, y) ∈ es₂)
private instance : DecidableRel paw.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ es₂ ∨ (y, x) ∈ es₂)))
private abbrev bridge : Finset (Fin 4) := {0, 1}
private abbrev extra : Finset (Fin 4) := {1, 2}
private abbrev tri : Finset (Fin 4) := {1, 2, 3}
private abbrev path : Finset (Fin 4) := {0, 1, 2}
private theorem leafB : Decomposes paw bridge {bridge} := .leaf (by decide +kernel)
private theorem leafE : Decomposes paw extra {extra} := .leaf (by decide +kernel)
private theorem leafT : Decomposes paw tri {tri} := .leaf (by decide +kernel)
private theorem first : Decomposes paw univ ({bridge} ∪ {tri}) :=
  .branch (by decide +kernel) leafB leafT
private theorem second : Decomposes paw univ (({bridge} ∪ {extra}) ∪ {tri}) :=
  .branch (S := univ) (A := path) (B := tri) (by decide +kernel)
    (.branch (by decide +kernel) leafB leafE) leafT
example : (({bridge} ∪ {extra}) ∪ {tri} : Finset _) ≠ ({bridge} ∪ {tri} : Finset _) := by
  decide +kernel
example : prune (({bridge} ∪ {extra}) ∪ {tri}) = prune ({bridge} ∪ {tri}) :=
  (prune_eq paw second).trans (prune_eq paw first).symm
example : checkMinimal paw univ {1, 2} 0 3 = false ∧ checkMinimal paw univ {1} 0 3 = true := by
  decide +kernel
example : atoms paw univ = {bridge, tri} ∧ extra ∉ atoms paw univ := by decide +kernel
example : prune (run paw [0, 1, 2, 3] 5 univ) = {bridge, tri} ∧
    prune (run paw [3, 2, 1, 0] 5 univ) = {bridge, tri} := by decide +kernel
example : atoms paw ({0, 3} : Finset (Fin 4)) = {{0}, {3}} ∧ atoms paw ∅ = ∅ := by decide +kernel

end CliqueSeparatorAtomsTest
