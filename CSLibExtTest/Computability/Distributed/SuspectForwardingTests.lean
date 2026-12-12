/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.SuspectForwarding
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Tests for suspect forwarding

* One step of the protocol: a computation event keeps the output and sends the set to every
  process; receiving `S` from `q` makes the output `(output ∪ S) \ {q}`.
* The perfect failure detector, which suspects exactly the processes that have crashed, is in the
  class `Q`, so the detector that suspect forwarding emulates from it is in `P`.
* Runs exist: with two processes that never crash and the history that suspects nobody, some run
  exists, and in every such run no output ever suspects a process.
-/

@[expose] public section

open Cslib.Distributed FailureDetector AsyncMessagePassing SuspectForwarding Filter

namespace CSLibExtTest.Computability.Distributed.SuspectForwarding

-- A computation event keeps the output and sends the set to every process.
example (s out : Set (Fin 3)) (p : Fin 3) :
    (forwarding s).trans p out 0 =
      (out, (Finset.univ : Finset (Fin 3)).val.map fun j => (j, s)) := by
  simp [forwarding]

-- Receiving `S` from `q` replaces the output by `(output ∪ S) \ {q}`.
example (s out S : Set (Fin 3)) (p q : Fin 3) :
    ((forwarding s).trans p out {(q, S)}).1 = (out ∪ S) \ {q} := by
  simp [forwarding]

-- The perfect failure detector: every process suspects exactly the processes that have crashed.
def perfectDetector (P : Type*) [Finite P] : Detector P := fun F => {fun _ t => F.crashedBy t}

-- It is in `Q`: weak completeness and strong accuracy.
theorem perfectDetector_mem_q {P : Type*} [Fintype P] :
    perfectDetector P ∈ DetectorClass.q.detectors := by
  refine ⟨fun F H hH => ?_, fun F H hH t p q hp _ => ?_⟩
  · rw [perfectDetector, Set.mem_singleton_iff] at hH
    subst hH
    have h : ∀ᶠ t in atTop, ∀ p : P, p ∈ F.crashed → p ∈ F.crashedBy t := by
      refine eventually_all.mpr fun p => ?_
      by_cases hp : p ∈ F.crashed
      · obtain ⟨c, hc⟩ := hp
        exact eventually_atTop.mpr ⟨c, fun t ht _ => F.mono ht hc⟩
      · exact Eventually.of_forall fun _ h => absurd h hp
    obtain ⟨T, hT⟩ := eventually_atTop.mp h
    obtain ⟨q, hq⟩ := F.exists_correct
    exact ⟨T, fun p hp => ⟨q, hq, fun t ht => hT t ht p hp⟩⟩
  · rw [perfectDetector, Set.mem_singleton_iff] at hH
    subst hH
    exact hp

-- So the detector emulated from it is in `P`.
example {P : Type*} [Fintype P] :
    emulated (perfectDetector P) ∈ DetectorClass.perfect.detectors :=
  (suspect_forwarding _).2.2.2.2.2.1 perfectDetector_mem_q

-- Two processes that never crash.
def noCrash : FailurePattern (Fin 2) where
  crashedBy _ := ∅
  mono _ _ _ := le_rfl
  exists_correct := ⟨0, fun _ h => h⟩

-- Some run exists for the history that suspects nobody.
example : ∃ C e, IsRun noCrash (fun _ _ => ∅) C e :=
  exists_isRun _ _

-- In every such run no output ever suspects a process.
example {C : ℕ → Config (Fin 2) (Set (Fin 2)) (Set (Fin 2))}
    {e : ℕ → Option (Event (Fin 2) (Set (Fin 2)))}
    (hR : IsRun noCrash (fun _ _ => ∅) C e) (t : ℕ) (r : Fin 2) : (C t).state r = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  obtain ⟨t₀, -, q, -, hp⟩ := hR.mem_state h
  exact hp

end CSLibExtTest.Computability.Distributed.SuspectForwarding
