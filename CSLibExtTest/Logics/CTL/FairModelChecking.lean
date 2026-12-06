/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.CTL.FairModelChecking

namespace Cslib.CTL.Fair.Tests

private abbrev Vertex := Fin 4

-- Vertex zero leads to the cycle, and three is a reachable dead end.
private def connected (s t : Vertex) : Bool :=
  (s == 0 && t == 1) || (s == 1 && t == 2) || (s == 2 && (t == 1 || t == 3))

private def exampleLTS : LTS Vertex Unit := ⟨fun s _ t => connected s t = true⟩

private instance (s t : Vertex) (a : Unit) : Decidable (exampleLTS.Tr s a t) :=
  inferInstanceAs (Decidable (connected s t = true))

private def accept (b : Bool) : Finset Vertex := if b then {1} else {2}
private def cycle : Finset Vertex := {1, 2}

-- The SCC meets two different fairness sets, and its starting vertex need not meet both.
example : (1 : Vertex) ∈ existsGloballyFin exampleLTS accept cycle := by decide

-- The start state itself must be good.
example : (0 : Vertex) ∉ existsGloballyFin exampleLTS accept cycle := by decide
example : (0 : Vertex) ∈ existsGloballyFin exampleLTS accept Finset.univ := by decide

-- State 0 is good, but its only route to the accepting loop at 2 passes through 1.
private def viaOne (s t : Vertex) : Bool :=
  (s == 0 && t == 1) || (s == 1 && t == 2) || (s == 2 && t == 2)

private def viaOneLTS : LTS Vertex Unit := ⟨fun s _ t => viaOne s t = true⟩

private instance (s t : Vertex) (a : Unit) : Decidable (viaOneLTS.Tr s a t) :=
  inferInstanceAs (Decidable (viaOne s t = true))

example : (0 : Vertex) ∈ existsGloballyFin viaOneLTS (fun _ : Unit => {2}) {0, 1, 2} := by
  decide

example : (0 : Vertex) ∉ existsGloballyFin viaOneLTS (fun _ : Unit => {2}) {0, 2} := by
  decide

-- A dead end does not become fair when there are no fairness obligations.
example : (3 : Vertex) ∉ existsGloballyFin exampleLTS (fun e : Empty => e.elim) Finset.univ := by
  decide

private theorem fairOne : HasFairRun exampleLTS (fun a => ↑(accept a)) 1 := by
  simpa only [HasFairRun, Finset.coe_univ] using
    (mem_existsGloballyFin.mp (by decide : (1 : Vertex) ∈
      existsGloballyFin exampleLTS accept Finset.univ))

private theorem notFairThree : ¬HasFairRun exampleLTS (fun a => ↑(accept a)) 3 := by
  intro h
  apply (by decide : (3 : Vertex) ∉ existsGloballyFin exampleLTS accept Finset.univ)
  apply mem_existsGloballyFin.mpr
  simpa only [HasFairRun, Finset.coe_univ] using h

example : ExistsNext exampleLTS (fun a => ↑(accept a)) {1} 0 :=
  existsNext_iff.mpr ⟨(), 1, by decide, rfl, fairOne⟩

-- Ordinary next can enter a dead end. Fair next cannot, even when it is the target.
example : exampleLTS.Tr 2 () 3 := by decide
example : ¬ExistsNext exampleLTS (fun a => ↑(accept a)) {3} 2 := by
  intro h
  obtain ⟨_, _, _, rfl, hf⟩ := existsNext_iff.mp h
  exact notFairThree hf

-- A zero-step until has no side condition, but still needs a fair suffix.
example : ExistsUntil exampleLTS (fun a => ↑(accept a)) ∅ {1} 1 :=
  existsUntil_iff.mpr ⟨fun _ => 1, 0, rfl, LTS.finiteRun_zero, rfl, fairOne,
    fun j hj => (Nat.not_lt_zero j hj).elim⟩

example : ¬ExistsUntil exampleLTS (fun a => ↑(accept a)) Set.univ {3} 2 := by
  intro h
  obtain ⟨ss, k, _, _, hk, hf, _⟩ := existsUntil_iff.mp h
  have hstate : ss k = 3 := hk
  exact notFairThree (hstate ▸ hf)

-- Meeting the sets in two different components is not enough.
private def separate (s t : Vertex) : Bool :=
  (s == 0 && (t == 1 || t == 2)) || ((s == 1 || s == 2) && s == t)

private def separateLTS : LTS Vertex Unit := ⟨fun s _ t => separate s t = true⟩

private instance (s t : Vertex) (a : Unit) : Decidable (separateLTS.Tr s a t) :=
  inferInstanceAs (Decidable (separate s t = true))

example : (0 : Vertex) ∉ existsGloballyFin separateLTS accept Finset.univ := by decide
example : (1 : Vertex) ∈ existsGloballyFin separateLTS (fun _ : Unit => {1}) Finset.univ := by
  decide

-- Reuse the ordinary CTL checker to exclude zero from the induced good-state graph.
private def goodAt (s : Vertex) (_ : Unit) : Prop := s ∈ cycle

private instance (s : Vertex) (a : Unit) : Decidable (goodAt s a) :=
  inferInstanceAs (Decidable (s ∈ cycle))

example : (1 : Vertex) ∈ satExistsGlobally exampleLTS goodAt accept (.atom ()) := by decide
example : (0 : Vertex) ∉ satExistsGlobally exampleLTS goodAt accept (.atom ()) := by decide

end Cslib.CTL.Fair.Tests
