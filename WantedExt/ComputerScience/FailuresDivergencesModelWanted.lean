/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.LTS.CSPObservations
public import Mathlib.Data.Set.Prod

@[expose] public section

namespace Cslib.LTS

universe u v

/-- Finite ordinary words with an optional final termination signal, encoded by `none`. -/
def cspObservationWords (Event : Type u) : Set (List (Option Event)) :=
  {s | ∃ w : List Event, s = w.map some ∨ s = w.map some ++ [none]}

/-- The trace domain of a failure set, allowing any refusal set. -/
def cspFailureTraces {Event : Type u}
    (F : Set (List (Option Event) × Set (Option Event))) : Set (List (Option Event)) :=
  {s | ∃ X, (s, X) ∈ F}

/-- A failure set paired with a divergence set. -/
abbrev CSPFailuresDivergences (Event : Type u) :=
  Set (List (Option Event) × Set (Option Event)) × Set (List (Option Event))

/-- The process space, refinement relation and least process of the failures-divergences model. -/
structure CSPFailuresDivergencesModel (Event : Type u) where
  /-- The healthy pairs of failure and divergence sets. -/
  carrier : Set (CSPFailuresDivergences Event)
  /-- Failures-divergences refinement. -/
  refines : CSPFailuresDivergences Event → CSPFailuresDivergences Event → Prop
  /-- The process allowing every admissible failure and divergence. -/
  bottom : CSPFailuresDivergences Event

/-- **The failures-divergences model of CSP.** The model consists exactly of pairs `(F, D)`
with admissible observation domains satisfying F1–F4 and D1–D3: the failure trace domain is
nonempty and prefix closed; refusals are downward closed and can include unoffered extensions;
an offered termination permits refusing all ordinary events; divergence floods all admissible
extensions of ordinary prefixes and all refusal sets, and is closed under removing a final
termination. Refusal sets are arbitrary subsets of `Option Event`; `some` denotes ordinary
events and `none` denotes termination, so the ordinary alphabet is `Set.range some`.

Every state of a labelled transition system is represented by its flooded failures and
divergences from `cspObservations`. Refinement reverses containment in both components. The
least element contains every admissible failure and divergence. The state universe `v` is
arbitrary; no finiteness or determinism is assumed.

Source: A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997,
author's 2005 revision, §8.3.1, “Building the model”,
https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf. -/
def_wanted failuresDivergencesModel (Event : Type u) :
    {N : CSPFailuresDivergencesModel Event //
      (∀ (F : Set (List (Option Event) × Set (Option Event)))
          (D : Set (List (Option Event))),
        (F, D) ∈ N.carrier ↔
          F ⊆ cspObservationWords Event ×ˢ (Set.univ : Set (Set (Option Event))) ∧
          D ⊆ cspObservationWords Event ∧
          ((cspFailureTraces F).Nonempty ∧
            ∀ s ∈ cspFailureTraces F, ∀ t : List (Option Event),
              t <+: s → t ∈ cspFailureTraces F) ∧
          (∀ (s : List (Option Event)) (X Y : Set (Option Event)),
            (s, X) ∈ F → Y ⊆ X → (s, Y) ∈ F) ∧
          (∀ (s : List (Option Event)) (X Y : Set (Option Event)),
            (s, X) ∈ F → (∀ a ∈ Y, s ++ [a] ∉ cspFailureTraces F) →
              (s, X ∪ Y) ∈ F) ∧
          (∀ s : List (Option Event), s ++ [none] ∈ cspFailureTraces F →
            (s, Set.range (some : Event → Option Event)) ∈ F) ∧
          (∀ (s : List Event) (t : List (Option Event)),
            s.map some ∈ D → t ∈ cspObservationWords Event → s.map some ++ t ∈ D) ∧
          (∀ (s : List (Option Event)) (X : Set (Option Event)),
            s ∈ D → (s, X) ∈ F) ∧
          (∀ s : List (Option Event), s ++ [none] ∈ D → s ∈ D)) ∧
      (∀ (State : Type v) (lts : LTS State (Option (Option Event))) (p : State),
        ((lts.cspObservations p).2.2.2, (lts.cspObservations p).2.1) ∈ N.carrier) ∧
      (∀ P ∈ N.carrier, ∀ Q ∈ N.carrier,
        N.refines P Q ↔ Q.1 ⊆ P.1 ∧ Q.2 ⊆ P.2) ∧
      N.bottom =
        (cspObservationWords Event ×ˢ (Set.univ : Set (Set (Option Event))),
          cspObservationWords Event) ∧
      N.bottom ∈ N.carrier ∧
      ∀ P ∈ N.carrier, N.refines N.bottom P}

end Cslib.LTS
