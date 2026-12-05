/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Set.Basic

/-!
# Compilation chains and robust satisfaction

A `CompilationChain` carries a source and a target `Language` over the same `Trace Event
Termination`, a witness that `Event` is nonempty, and a map of partial programs. In each language
linking is total on contexts and partial programs. No other structure on programs or contexts,
and no determinism, existence of traces, or compiler correctness, is required.

A `Prefix` records events followed either by a visible termination outcome or by an open end.
A terminated prefix requires the exact trace, including the outcome. An open prefix requires
only the initial events, with positions in an infinite trace indexed from zero. In particular,
the empty open prefix is a prefix of every trace, as `Prefix.open_nil_isPrefixOf` shows. A whole
program produces a prefix only if its behavior contains a trace extending that prefix.

Trace properties are sets of traces; hyperproperties are sets of behaviors. Whole-program
satisfaction compares the behavior with the property by subset or by membership, respectively.
Robust satisfaction checks the corresponding condition separately for every linking context,
including adversarial ones. With no contexts, both robust conditions are vacuous. An empty
behavior satisfies every trace property, and it satisfies a hyperproperty only when that
hyperproperty contains the empty set.

## References

* Carmine Abate, Roberto Blanco, Deepak Garg, Cătălin Hriţcu, Marco Patrignani and Jérémy Thibault,
  *Journey Beyond Full Abstraction: Exploring Robust Property Preservation for Secure Compilation*,
  2019 IEEE 32nd Computer Security Foundations Symposium (CSF),
  <https://doi.org/10.1109/CSF.2019.00025>. In the extended version,
  [arXiv:1807.04603v6](https://arxiv.org/abs/1807.04603v6), see §2.1 (pp. 4–5) for chains and
  trace-property satisfaction, §2.2 (p. 5) for prefix production, §3.1 (p. 6) for behaviors and
  hyperproperty satisfaction, and Appendix B.1 (p. 17) for the CompCert-inspired event-based trace
  and prefix model.
-/

@[expose] public section

namespace Cslib.Security.SecureCompilation

universe u v p c w sp sc sw tp tc tw

/-- **Execution trace.** An infinite stream $\mathbb{N} \to E$, a finite list of events in `Event`
followed by a visible outcome in `Termination`, or a finite list followed by silent divergence.
The two finite cases allow an empty event list. Source: Abate et al., arXiv:1807.04603v6,
Appendix B.1 (p. 17). -/
inductive Trace (Event : Type u) (Termination : Type v) where
  /-- Infinitely many events, indexed from zero. -/
  | infinite (events : Nat → Event)
  /-- Finitely many events followed by a visible termination outcome. -/
  | terminated (events : List Event) (outcome : Termination)
  /-- Finitely many events followed by silent divergence. -/
  | diverged (events : List Event)

/-- **Finite trace prefix.** A finite list of events followed either by the open-end symbol
$\circ$ or by a visible termination outcome $\varepsilon$ in `Termination`. There is no
silent-divergence constructor for prefixes. Source: Abate et al., arXiv:1807.04603v6,
Appendix B.1 (p. 17). -/
inductive Prefix (Event : Type u) (Termination : Type v) where
  /-- Only the events in the list have been observed. -/
  | open (events : List Event)
  /-- Both the list of events and the termination outcome have been observed. -/
  | terminated (events : List Event) (outcome : Termination)

namespace Prefix

variable {Event : Type u} {Termination : Type v}

/-- **Prefix of an execution trace.** A terminated prefix matches precisely the trace with the
same list of events and the same termination outcome. An open prefix matches a finite trace
(terminated or silently divergent) if its list is an initial segment of the trace's event list;
it matches an infinite trace if the event at each position of the prefix agrees with the event
at that zero-based position in the stream. Source: Abate et al., arXiv:1807.04603v6,
Appendix B.1 (p. 17). -/
def IsPrefixOf : Prefix Event Termination → Trace Event Termination → Prop
  | .terminated events outcome, t => t = .terminated events outcome
  | .open events, .infinite stream => ∀ i : Fin events.length, events[i] = stream i
  | .open events, .terminated traceEvents _ | .open events, .diverged traceEvents =>
    events <+: traceEvents

/- The terminated case of `IsPrefixOf`. -/
theorem terminated_isPrefixOf_iff {events : List Event} {outcome : Termination}
    {t : Trace Event Termination} :
    (Prefix.terminated events outcome).IsPrefixOf t ↔ t = .terminated events outcome :=
  Iff.rfl

/- The infinite-trace case for an open prefix. -/
theorem open_isPrefixOf_infinite_iff {events : List Event} {stream : Nat → Event} :
    (Prefix.open events : Prefix Event Termination).IsPrefixOf (.infinite stream) ↔
      ∀ i : Fin events.length, events[i] = stream i :=
  Iff.rfl

/- The visibly terminated trace case for an open prefix. -/
theorem open_isPrefixOf_terminated_iff {events traceEvents : List Event} {outcome : Termination} :
    (Prefix.open events).IsPrefixOf (.terminated traceEvents outcome) ↔ events <+: traceEvents :=
  Iff.rfl

/- The silently divergent trace case for an open prefix. -/
theorem open_isPrefixOf_diverged_iff {events traceEvents : List Event} :
    (Prefix.open events : Prefix Event Termination).IsPrefixOf (.diverged traceEvents) ↔
      events <+: traceEvents :=
  Iff.rfl

/-- **Empty open prefix.** With no events and no termination observation, the open prefix
`[]` is a prefix of every trace, including traces with no events. -/
theorem open_nil_isPrefixOf (t : Trace Event Termination) : (Prefix.open []).IsPrefixOf t := by
  cases t with
  | infinite stream => exact open_isPrefixOf_infinite_iff.mpr fun i => Fin.elim0 i
  | terminated events outcome => exact open_isPrefixOf_terminated_iff.mpr ⟨events, rfl⟩
  | diverged events => exact open_isPrefixOf_diverged_iff.mpr ⟨events, rfl⟩

end Prefix

/-- **Linking language.** For a trace type `T` and types `P`, `C` and `W` of partial programs,
contexts and whole programs, a language supplies a total linking operation $C[P]$ and a semantics
assigning each whole program $W$ its set of traces $\mathrm{Behav}(W)$. The trace judgment
$W \rightsquigarrow t$ is membership in this set. Source: Abate et al., arXiv:1807.04603v6,
§2.1 (p. 4) and §3.1 (p. 6). -/
structure Language (T : Type u) (P : Type p) (C : Type c) (W : Type w) where
  /-- Link any context and partial program into a whole program. -/
  link : C → P → W
  /-- The set of traces produced by a whole program. -/
  behavior : W → Set T

/-- **Compilation chain.** Source and target linking languages share the same event-based
trace type `Trace Event Termination`, with a nonempty `Event` alphabet. The compiler maps each
source partial program $P$ to a target partial program $P{\downarrow}$. No preservation
condition is part of the data. Source: Abate et al., arXiv:1807.04603v6, §2.1 (pp. 4–5) and
Appendix B.1 (p. 17). -/
structure CompilationChain (Event : Type u) (Termination : Type v)
    (SP : Type sp) (SC : Type sc) (SW : Type sw) (TP : Type tp) (TC : Type tc) (TW : Type tw) where
  /-- The common alphabet of ordinary events is nonempty. -/
  eventNonempty : Nonempty Event
  /-- The source language, with partial programs `SP`, contexts `SC` and whole programs `SW`. -/
  source : Language (Trace Event Termination) SP SC SW
  /-- The target language, with partial programs `TP`, contexts `TC` and whole programs `TW`. -/
  target : Language (Trace Event Termination) TP TC TW
  /-- Translate a source partial program into a target partial program. -/
  compile : SP → TP

namespace Language

section Constructor

variable {T : Type u} {P : Type p} {C : Type c} {W : Type w}

/- Linking in an explicitly constructed language uses the supplied linking function. -/
theorem link_mk (link : C → P → W) (semantics : W → Set T) (ctx : C) (program : P) :
    (Language.mk link semantics).link ctx program = link ctx program :=
  rfl

/- The behavior of an explicitly constructed language is its supplied trace set. -/
theorem behavior_mk (link : C → P → W) (semantics : W → Set T) (whole : W) :
    (Language.mk link semantics).behavior whole = semantics whole :=
  rfl

end Constructor

section Prefix

variable {Event : Type u} {Termination : Type v}
  {Partial : Type p} {Context : Type c} {Whole : Type w}
  {L : Language (Trace Event Termination) Partial Context Whole}

/-- **Production of a finite prefix.** A whole program $W$ produces a finite prefix $m$ if
some trace $t \in \mathrm{Behav}(W)$ extends $m$. Source: Abate et al., arXiv:1807.04603v6,
§2.2 (p. 5) and Appendix B.1 (p. 17). -/
def ProducesPrefix (L : Language (Trace Event Termination) Partial Context Whole) (W : Whole)
    (m : Prefix Event Termination) : Prop :=
  ∃ t ∈ L.behavior W, m.IsPrefixOf t

/- Introduce or eliminate prefix production using an extending trace from the behavior. -/
theorem produces_prefix_iff {W : Whole} {m : Prefix Event Termination} :
    L.ProducesPrefix W m ↔ ∃ t ∈ L.behavior W, m.IsPrefixOf t :=
  Iff.rfl

/-- **Production of the empty open prefix.** A whole program produces the empty open prefix
exactly when its behavior is nonempty. -/
theorem produces_open_nil_iff {W : Whole} :
    L.ProducesPrefix W (.open []) ↔ (L.behavior W).Nonempty := by
  constructor
  · rintro ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, ht, Prefix.open_nil_isPrefixOf t⟩

end Prefix

section Satisfaction

variable {T : Type u} {Partial : Type p} {Context : Type c} {Whole : Type w}
  (L : Language T Partial Context Whole)

/-- **Satisfaction of a trace property.** A whole program $W$ satisfies the set of allowed
traces $\pi$ if $\mathrm{Behav}(W) \subseteq \pi$. Source: Abate et al., arXiv:1807.04603v6,
§2.1 (p. 4). -/
def SatisfiesTraceProperty (W : Whole) (π : Set T) : Prop :=
  L.behavior W ⊆ π

/-- **Satisfaction of a hyperproperty.** A whole program $W$ satisfies the set of allowed
behaviors $H$ if $\mathrm{Behav}(W) \in H$. Source: Abate et al., arXiv:1807.04603v6, §3.1
(p. 6). -/
def SatisfiesHyperproperty (W : Whole) (H : Set (Set T)) : Prop :=
  L.behavior W ∈ H

/-- **Robust satisfaction of a trace property.** A partial program $P$ satisfies $\pi$
robustly if for every context $C$ in its language the linked whole program $C[P]$ satisfies
$\mathrm{Behav}(C[P]) \subseteq \pi$. Source: Abate et al., arXiv:1807.04603v6, §2.1 (p. 4). -/
def RobustlySatisfiesTraceProperty (P : Partial) (π : Set T) : Prop :=
  ∀ C : Context, L.SatisfiesTraceProperty (L.link C P) π

/-- **Robust satisfaction of a hyperproperty.** A partial program $P$ satisfies $H$ robustly
if for every context $C$ in its language the linked whole program $C[P]$ satisfies
$\mathrm{Behav}(C[P]) \in H$. Source: Abate et al., arXiv:1807.04603v6, §3.1 (p. 6). -/
def RobustlySatisfiesHyperproperty (P : Partial) (H : Set (Set T)) : Prop :=
  ∀ C : Context, L.SatisfiesHyperproperty (L.link C P) H

variable {L}

/- Whole-program trace-property satisfaction is inclusion of behaviors. -/
theorem satisfies_trace_property_iff {W : Whole} {π : Set T} :
    L.SatisfiesTraceProperty W π ↔ L.behavior W ⊆ π :=
  Iff.rfl

/- Whole-program hyperproperty satisfaction is membership of the behavior. -/
theorem satisfies_hyperproperty_iff {W : Whole} {H : Set (Set T)} :
    L.SatisfiesHyperproperty W H ↔ L.behavior W ∈ H :=
  Iff.rfl

/- Introduce or eliminate robust trace-property satisfaction at a linking context. -/
theorem robustly_satisfies_trace_property_iff {P : Partial} {π : Set T} :
    L.RobustlySatisfiesTraceProperty P π ↔ ∀ C, L.SatisfiesTraceProperty (L.link C P) π :=
  Iff.rfl

/- Introduce or eliminate robust hyperproperty satisfaction at a linking context. -/
theorem robustly_satisfies_hyperproperty_iff {P : Partial} {H : Set (Set T)} :
    L.RobustlySatisfiesHyperproperty P H ↔ ∀ C, L.SatisfiesHyperproperty (L.link C P) H :=
  Iff.rfl

end Satisfaction

end Language

end Cslib.Security.SecureCompilation
