/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.RotorRouterUnicycle

open RotorRouter Function Finset

namespace RotorRouterUnicycleTest

-- Vertex 0 has a loop followed by two distinct arcs to 1. Vertex 1 has two
-- distinct arcs back to 0. Both halves are balanced, with degrees 3 and 2.
private def d (v : Fin 2) := if v = 0 then 2 else 1
private def dest (v : Fin 2) (i : Fin (d v + 1)) : Fin 2 :=
  if v = 0 ∧ i.val ≠ 0 then 1 else 0
private def start : State d := (0, fun _ => 0)
private theorem good : Unicycle dest start := (check_iff dest _).mp (by decide +kernel)
private theorem bal : Balanced dest := by unfold Balanced; decide +kernel
private def labels (s : State d) (n : ℕ) := (trace dest s n).map (fun a => (a.1.val, a.2.val))

-- Turning before moving, with wraparound, really does use both members of each pair.
example : labels start 5 = [(0, 1), (1, 1), (0, 2), (1, 0), (0, 0)] := by decide +kernel
example : departures dest start 5 0 = 3 ∧ departures dest start 5 1 = 2 := by decide +kernel
example : (step dest)^[5] start = start := (euler_tour dest bal good).2.2
example : minimalPeriod (step dest) start = 5 := by
  rw [period_eq dest bal good]; decide +kernel
-- The chip has come home after just two steps, but its rotors have not.
example : ((step dest)^[2] start).1 = 0 ∧ (step dest)^[2] start ≠ start := by decide +kernel
example : rewind? dest (step dest start) = some start := by decide +kernel
-- The final traversal is the loop: undoing it leaves the chip at 0 but rewinds its rotor.
example : rewind? dest start = some ((step dest)^[4] start) := by decide +kernel

-- Moving the mark off the unique cycle makes a transient state. The first
-- actual step enters the recurrent set. There is no unicycle predecessor to rewind to.
private def off : State d := (1, fun _ => 0)
example : check dest off = false ∧ check dest (step dest off) = true ∧
    rewind? dest off = none := by decide +kernel
example : ¬Unicycle dest off := by rw [← check_iff]; decide +kernel

-- Two orbit classes, each of length five. Verify the abstract orbit/tree
-- correspondence against a count of all 12 concrete chip-and-rotor states.
private def valid := (univ : Finset (State d)).filter fun s => check dest s
example : valid.card = 10 := by decide +kernel
private theorem cardU : Nat.card {s // Unicycle dest s} = 10 := by
  let equiv : ↥valid ≃ {s // Unicycle dest s} := Equiv.subtypeEquivRight fun s => by
    simp only [valid, mem_filter, mem_univ, true_and, check_iff]
  rw [← Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel
example : Nat.card (TreesAt dest 0) = 2 := by
  have h := unicycle_count dest bal 0; rw [cardU] at h
  have num : Fintype.card (Arc d) = 5 := by decide +kernel
  rw [num] at h; omega
example : Nat.card (Orbits dest) = 2 := by
  have h := Nat.card_congr (phaseEquiv dest bal); rw [Nat.card_prod, cardU] at h
  have num : Nat.card (Arc d) = 5 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [num] at h; omega

-- Sink-free and strongly connected does not mean Eulerian. Two parallel arcs
-- go 0 → 1, but there is only one return arc: the unicycle needs four steps, not three.
private def unequal (v : Fin 2) := if v = 0 then 1 else 0
private def alt (v : Fin 2) (_ : Fin (unequal v + 1)) : Fin 2 := 1 - v
private def us : State unequal := (0, fun _ => 0)
example : ¬Balanced alt ∧ check alt us = true := by unfold Balanced; decide +kernel
example : (step alt)^[4] us = us ∧ (step alt)^[3] us ≠ us := by decide +kernel
private theorem altStrong : Strong alt := by
  intro i j; by_cases eq : i = j
  · exact eq ▸ Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single; refine ⟨0, ?_⟩
    exact (by decide +kernel : ∀ u v : Fin 2, u ≠ v → alt u 0 = v) i j eq
example : us ∈ periodicPts (step alt) :=
  (recurrent_iff alt altStrong us).mpr ((check_iff alt us).mp (by decide +kernel))

-- Without strong connectivity, a chip can be periodic while a separate rotor
-- cycle persists forever in an unvisited component.
private def loops (v : Fin 2) (_ : Fin ((fun _ : Fin 2 => 0) v + 1)) := v
private def stuck : State (fun _ : Fin 2 => 0) := (0, fun _ => 0)
example : step loops stuck = stuck ∧ check loops stuck = false := by decide +kernel

-- A fixed arc need not pick out a unique phase on an unbalanced unicycle orbit.
-- The sole return arc out of vertex 1 is about to be used at two distinct states.
example : nextArc ((step alt)^[1] us) = nextArc ((step alt)^[3] us) ∧
    (step alt)^[1] us ≠ (step alt)^[3] us ∧
    (trace alt us 4).count (Sigma.mk (1 : Fin 2) 0) = 2 := by decide +kernel

end RotorRouterUnicycleTest
