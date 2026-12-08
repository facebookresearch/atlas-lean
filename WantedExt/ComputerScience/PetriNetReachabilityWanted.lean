/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Logic.Relation

/-! # Reachability set and labelled reachability graph of a Petri net -/

@[expose] public section

namespace Cslib.MarkedPlaceTransitionNet

/-- The set of markings reachable from the initial marking. -/
def reachabilitySet {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) : Set (PlaceTransitionNet.Marking P) :=
  {M | N.toPlaceTransitionNet.toLTS.CanReach N.initial M}

/-- The finite lists of transitions executable from the net's initial marking, including the
empty list. -/
def firingSequences {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) : Set (List T) :=
  N.toPlaceTransitionNet.toLTS.traces N.initial

/-- The labelled directed graph whose vertices are the markings reachable from the initial
marking. There is an edge labelled `t` from `M` to `M'` exactly when firing `t` at `M` yields
`M'`. -/
def reachabilityGraph {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) :
    LTS {M : PlaceTransitionNet.Marking P // M ∈ N.reachabilitySet} T :=
  N.toPlaceTransitionNet.toLTS.generatedBy N.initial

/-- For a marked net `N` and target marking `M`, the proposition that `M` belongs to the
reachability set of `N` from its initial marking. -/
def ReachabilityProblem {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) (M : PlaceTransitionNet.Marking P) : Prop :=
  M ∈ N.reachabilitySet

/-- **Petri-net reachability by finite executions and unlabelled paths.** A marking belongs to the
reachability set exactly when the finite-sequence evaluator returns it from the initial marking.
The firing language consists exactly of lists on which that evaluator succeeds. The graph has
reachable markings as vertices, and an edge labelled by a transition exactly when the one-step
evaluator returns its target. Reachability also coincides with the reflexive-transitive closure
of the unlabelled one-step firing relation. Empty firing sequences are included. The
prerequisite provides finite places and transitions and a nonempty combined vertex type; neither
sort separately must be inhabited. Arc weights and token counts are arbitrary natural numbers,
with no capacity or finite-state assumption.

Sources: T. Murata, "Petri nets: Properties, analysis and applications", *Proceedings of the IEEE*
77(4):541–580, 1989, §IV-A; J. Esparza and M. Nielsen, "Decidability issues for Petri nets – a
survey", BRICS RS-94-8, 1994, §§2–3, https://arxiv.org/abs/2411.01592. Esparza and Nielsen
treat unit-weight nets. The cited sources do not state the equivalences for these Lean
evaluators. -/
theorem_wanted reachability_characterization {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) :
    (∀ M : PlaceTransitionNet.Marking P,
      M ∈ N.reachabilitySet ↔
        ∃ σ : List T, N.toPlaceTransitionNet.run? N.initial σ = some M) ∧
    (∀ σ : List T,
      σ ∈ N.firingSequences ↔ (N.toPlaceTransitionNet.run? N.initial σ).isSome) ∧
    (∀ (M M' : {M : PlaceTransitionNet.Marking P // M ∈ N.reachabilitySet}) (t : T),
      N.reachabilityGraph.Tr M t M' ↔
        N.toPlaceTransitionNet.fire? M.val t = some M'.val) ∧
    (∀ M : PlaceTransitionNet.Marking P,
      M ∈ N.reachabilitySet ↔
        Relation.ReflTransGen
          (fun M M' : PlaceTransitionNet.Marking P =>
            ∃ t : T, N.toPlaceTransitionNet.toLTS.Tr M t M') N.initial M)

end Cslib.MarkedPlaceTransitionNet
