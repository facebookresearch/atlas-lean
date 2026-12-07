/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.PlaceTransitionNet

@[expose] public section

namespace Cslib.PlaceTransitionNet

/-- Transitions with an output arc to some place in `S`. -/
def incomingTransitions {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) (S : Set P) : Set T :=
  {t | ∃ p ∈ S, 0 < N.output t p}

/-- Transitions with an input arc from some place in `S`. -/
def outgoingTransitions {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) (S : Set P) : Set T :=
  {t | ∃ p ∈ S, 0 < N.input p t}

end Cslib.PlaceTransitionNet

namespace Cslib.MarkedPlaceTransitionNet

/-- Predicates specifying siphons, traps, and traps marked at the initial marking. -/
structure SiphonsAndTraps {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) where
  IsSiphon : Set P → Prop
  IsTrap : Set P → Prop
  IsMarkedTrap : Set P → Prop
  isSiphon_iff : ∀ S, IsSiphon S ↔ S.Nonempty ∧
    N.toPlaceTransitionNet.incomingTransitions S ⊆
      N.toPlaceTransitionNet.outgoingTransitions S
  isTrap_iff : ∀ Q, IsTrap Q ↔ Q.Nonempty ∧
    N.toPlaceTransitionNet.outgoingTransitions Q ⊆
      N.toPlaceTransitionNet.incomingTransitions Q
  isMarkedTrap_iff : ∀ Q, IsMarkedTrap Q ↔ IsTrap Q ∧ ∃ p ∈ Q, 0 < N.initial p

/-- **Siphons and traps in an ordinary Petri net.** A siphon is a nonempty place set
whose incoming transitions are contained in its outgoing transitions: every transition
producing into the set also consumes from it. A trap is a nonempty place set with the
reverse inclusion: every transition consuming from the set also produces into it.
A trap is marked at the initial marking exactly when some member place has a positive
token count. The three predicates are specified by `SiphonsAndTraps`.

Source: T. Murata, "Petri nets: Properties, analysis and applications", *Proceedings
of the IEEE* 77(4):541–580, 1989, §VI-B, item 3. -/
def_wanted siphonsAndTraps {P T : Type*} [Fintype P] [Fintype T]
    (N : MarkedPlaceTransitionNet P T) (hN : N.toPlaceTransitionNet.IsOrdinary) :
    SiphonsAndTraps N

end Cslib.MarkedPlaceTransitionNet
