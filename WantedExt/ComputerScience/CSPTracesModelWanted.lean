/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.CSPObservations

@[expose] public section

namespace Cslib.LTS

/-- Finite ordinary-event words with an optional final termination signal `none`. -/
def cspTraceWords (Event : Type*) : Set (List (Option Event)) :=
  {s | ∃ u : List Event, s = u.map some ∨ s = u.map some ++ [none]}

/-- The CSP traces model consists of nonempty, prefix-closed sets of admissible traces. -/
def cspTracesModel (Event : Type*) : Set (Set (List (Option Event))) :=
  {T | T ⊆ cspTraceWords Event ∧ T.Nonempty ∧
    ∀ s ∈ T, ∀ t : List (Option Event), t <+: s → t ∈ T}

/-- Trace refinement orders processes by reverse containment of their CSP trace sets. -/
def cspTraceRefines {State Event : Type*}
    (lts : LTS State (Option (Option Event))) (p q : State) : Prop :=
  (lts.cspObservations q).1.1 ⊆ (lts.cspObservations p).1.1

/-- Trace-equivalent processes have the same CSP trace set. -/
def cspTraceEquivalent {State Event : Type*}
    (lts : LTS State (Option (Option Event))) (p q : State) : Prop :=
  (lts.cspObservations p).1.1 = (lts.cspObservations q).1.1

/-- **The traces model of CSP.** The observation alphabet is `Option Event`, with `none`
representing termination. Its admissible words are finite ordinary-event words, optionally
followed by one final termination signal. The traces model is exactly the nonempty,
prefix-closed subsets of these words. Every state of an arbitrary labelled transition system
is represented in this model by its existing CSP trace set. Trace refinement is reverse
containment, and trace equivalence is mutual trace refinement.

Source: A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997,
author's 2005 revision, §1.3 (The traces model and traces refinement) and §8.2 (The traces model),
https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf. -/
theorem_wanted csp_traces_model {State Event : Type*}
    (lts : LTS State (Option (Option Event))) :
    (∀ s : List (Option Event), s ∈ cspTraceWords Event ↔
      ∃ u : List Event, s = u.map some ∨ s = u.map some ++ [none]) ∧
    (∀ T : Set (List (Option Event)), T ∈ cspTracesModel Event ↔
      T ⊆ cspTraceWords Event ∧ T.Nonempty ∧
        ∀ s ∈ T, ∀ t : List (Option Event), t <+: s → t ∈ T) ∧
    (∀ p : State, (lts.cspObservations p).1.1 ∈ cspTracesModel Event) ∧
    (∀ p q : State, cspTraceRefines lts p q ↔
      (lts.cspObservations q).1.1 ⊆ (lts.cspObservations p).1.1) ∧
    (∀ p q : State, cspTraceEquivalent lts p q ↔
      cspTraceRefines lts p q ∧ cspTraceRefines lts q p)

end Cslib.LTS
