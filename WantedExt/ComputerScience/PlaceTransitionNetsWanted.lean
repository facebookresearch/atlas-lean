/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.PlaceTransitionNet

public section

namespace Cslib.PlaceTransitionNet

/-- **Place/transition Petri nets from weighted arcs.** For finite place and transition
types, their tagged union represents disjoint node sets and must be nonempty. A bipartite
arc set with positive natural weights and an initial marking determines a marked net.
Its weights extend the given weights by zero outside the arc set, its presets and postsets
are the incoming and outgoing nodes, and it is ordinary exactly when all arc weights are one.
A transition is enabled exactly when the old marking covers every input arc weight.
Firing consumes the input tokens and produces the output tokens at every place.
A specified finite transition list fires exactly when there is a chain of markings with
those transition labels in that order, including the empty list.

This construction uses the existing `MarkedPlaceTransitionNet` and `PlaceTransitionNet`
semantics. Either node sort may be empty. Sources: T. Murata, "Petri nets: Properties,
analysis and applications", Proceedings of the IEEE 77(4):541–580, 1989, §II, Table 2
and §IV-A; J. Esparza and M. Nielsen, "Decidability issues for Petri nets – a survey",
BRICS RS-94-8, 1994, §2, https://arxiv.org/abs/2411.01592. -/
def_wanted ofWeightedArcs {P T : Type*} [Fintype P] [Fintype T]
    (nonempty : Nonempty (P ⊕ T)) (F : Set ((P ⊕ T) × (P ⊕ T)))
    (bipartite : ∀ a ∈ F,
      (∃ (p : P) (t : T), a = (Sum.inl p, Sum.inr t)) ∨
      (∃ (t : T) (p : P), a = (Sum.inr t, Sum.inl p)))
    (W : F → {w : ℕ // 0 < w}) (M₀ : Marking P) :
    {N : MarkedPlaceTransitionNet P T //
      let net := N.toPlaceTransitionNet
      N.initial = M₀ ∧
      (∀ (x y : P ⊕ T) (h : (x, y) ∈ F),
        net.weight x y = (W ⟨(x, y), h⟩).val) ∧
      (∀ x y : P ⊕ T, (x, y) ∉ F → net.weight x y = 0) ∧
      (∀ x y : P ⊕ T, x ∈ net.preset y ↔ (x, y) ∈ F) ∧
      (∀ x y : P ⊕ T, y ∈ net.postset x ↔ (x, y) ∈ F) ∧
      (net.IsOrdinary ↔ ∀ a : F, (W a).val = 1) ∧
      (∀ (M : Marking P) (t : T),
        net.Enabled M t ↔ ∀ (p : P) (h : (Sum.inl p, Sum.inr t) ∈ F),
          (W ⟨(Sum.inl p, Sum.inr t), h⟩).val ≤ M p) ∧
      (∀ (M M' : Marking P) (t : T),
        net.toLTS.Tr M t M' ↔ net.Enabled M t ∧
          ∀ p : P, M' p = M p - net.input p t + net.output t p) ∧
      (∀ (M : Marking P) (t : T), net.Enabled M t →
        net.toLTS.Tr M t (fun p => M p - net.input p t + net.output t p)) ∧
      (∀ (M M' : Marking P) (ts : List T),
        net.toLTS.MTr M ts M' ↔
          ∃ ms : Fin (ts.length + 1) → Marking P,
            ms 0 = M ∧ ms (Fin.last ts.length) = M' ∧
            ∀ i : Fin ts.length,
              net.toLTS.Tr (ms i.castSucc) (ts.get i) (ms i.succ))}

end Cslib.PlaceTransitionNet
