/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

/-!
# Compilation chains and robust satisfaction

The secure-compilation framework of Abate et al.: a compilation chain of source and target
languages over a shared event-based trace model, finite prefixes with the prefix relation,
whole-program behaviours, prefix production, and satisfaction — robustly, over every linking
context — of trace properties and hyperproperties.

* `compilationChainRobustSatisfaction`: the framework's notions for a compilation chain
  (prefix relation, prefix production in each language, whole-program and robust satisfaction
  of trace properties and hyperproperties in each language), pinned by their defining
  equations (Abate et al., Sections 2.1 and 3.1 and Appendix B.1).
-/

@[expose] public section

namespace Cslib.CompilationChainRobustSatisfactionWanted

/-- **Execution trace.** An infinite stream of events (`infinite`), a finite list of events
ended by a visible termination outcome (`terminated`), or a finite list of events ended by
silent divergence (`diverged`).

Source: C. Abate et al., arXiv:1807.04603v6, Appendix B.1. -/
inductive Trace (Event Termination : Type*) where
  /-- Infinitely many events, indexed from zero. -/
  | infinite (events : Nat → Event)
  /-- Finitely many events followed by a visible termination outcome. -/
  | terminated (events : List Event) (outcome : Termination)
  /-- Finitely many events followed by silent divergence. -/
  | diverged (events : List Event)

/-- **Finite prefix.** A finite list of events ended by a visible termination outcome
(`terminated`) or by the open end `○` (`open`), which may still be extended. There is no
silent-divergence prefix.

Source: C. Abate et al., arXiv:1807.04603v6, Appendix B.1. -/
inductive Prefix (Event Termination : Type*) where
  /-- Only the events in the list have been observed. -/
  | open (events : List Event)
  /-- Both the list of events and the termination outcome have been observed. -/
  | terminated (events : List Event) (outcome : Termination)

/-- **Linking language.** For a trace type `T` and types `P`, `C` and `W` of partial programs,
contexts and whole programs: a total linking operation `C[P]` and a semantics assigning each
whole program its behaviour `Behav(W)`, the set of traces `t` with `W ↝ t`. No structure on
programs or contexts is assumed.

Source: C. Abate et al., arXiv:1807.04603v6, Section 2.1. -/
structure Language (T P C W : Type*) where
  /-- Link any context and partial program into a whole program. -/
  link : C → P → W
  /-- The set of traces produced by a whole program. -/
  behavior : W → Set T

/-- **Compilation chain.** Source and target languages sharing the trace type
`Trace Event Termination` over a nonempty common event alphabet, with a compiler mapping
each source partial program `P` to a target partial program `P↓`. No preservation condition
is part of the data.

Source: C. Abate et al., arXiv:1807.04603v6, Section 2.1. -/
structure CompilationChain (Event Termination SP SC SW TP TC TW : Type*) where
  /-- The common alphabet of ordinary events is nonempty. -/
  eventNonempty : Nonempty Event
  /-- The source language, with partial programs `SP`, contexts `SC` and whole programs `SW`. -/
  source : Language (Trace Event Termination) SP SC SW
  /-- The target language, with partial programs `TP`, contexts `TC` and whole programs `TW`. -/
  target : Language (Trace Event Termination) TP TC TW
  /-- Translate a source partial program into a target partial program. -/
  compile : SP → TP

/-- **Framework notions.** The defined predicates of the secure-compilation framework for one
compilation chain: the prefix relation on the shared trace model, prefix production and
whole-program and robust satisfaction of trace properties and hyperproperties in each of the
two languages. Each field is pinned by its defining equation in
`compilationChainRobustSatisfaction`. -/
structure RobustSatisfactionNotions {Event Termination SP SC SW TP TC TW : Type*}
    (chain : CompilationChain Event Termination SP SC SW TP TC TW) where
  /-- The prefix relation between finite prefixes and traces. -/
  isPrefixOf : Prefix Event Termination → Trace Event Termination → Prop
  /-- Prefix production by source whole programs. -/
  producesSource : SW → Prefix Event Termination → Prop
  /-- Prefix production by target whole programs. -/
  producesTarget : TW → Prefix Event Termination → Prop
  /-- Trace-property satisfaction by source whole programs. -/
  satisfiesTraceSource : SW → Set (Trace Event Termination) → Prop
  /-- Trace-property satisfaction by target whole programs. -/
  satisfiesTraceTarget : TW → Set (Trace Event Termination) → Prop
  /-- Robust trace-property satisfaction by source partial programs. -/
  robustTraceSource : SP → Set (Trace Event Termination) → Prop
  /-- Robust trace-property satisfaction by target partial programs. -/
  robustTraceTarget : TP → Set (Trace Event Termination) → Prop
  /-- Hyperproperty satisfaction by source whole programs. -/
  satisfiesHyperSource : SW → Set (Set (Trace Event Termination)) → Prop
  /-- Hyperproperty satisfaction by target whole programs. -/
  satisfiesHyperTarget : TW → Set (Set (Trace Event Termination)) → Prop
  /-- Robust hyperproperty satisfaction by source partial programs. -/
  robustHyperSource : SP → Set (Set (Trace Event Termination)) → Prop
  /-- Robust hyperproperty satisfaction by target partial programs. -/
  robustHyperTarget : TP → Set (Set (Trace Event Termination)) → Prop

/-- **Compilation chains and robust satisfaction.** For a compilation chain — source and target
languages with total linking `C[P]` and behaviours `Behav(W)` over the shared event-based
trace model with nonempty events, plus a compiler `P ↦ P↓` — the framework's notions: the
prefix relation (a terminated prefix extends only to the completed trace it ends; an open
prefix constrains only the initial events, so `○` cannot distinguish divergence from later
events or termination); prefix production (`W ↝ m` iff some `t ∈ Behav(W)` extends `m`); and
whole-program and robust satisfaction of trace properties (`Behav(W) ⊆ π`, robustly over every
context `C`) and hyperproperties (`Behav(W) ∈ H`, robustly over every context `C`), in each
language — an adversarial context included.

Source: C. Abate, R. Blanco, D. Garg, C. Hriţcu, M. Patrignani and J. Thibault, "Journey
beyond full abstraction: exploring robust property preservation for secure compilation",
32nd IEEE Computer Security Foundations Symposium (CSF 2019), arXiv:1807.04603v6,
https://arxiv.org/abs/1807.04603v6, Sections 2.1 and 3.1 and Appendix B.1. -/
public def_wanted compilationChainRobustSatisfaction
    {Event Termination SP SC SW TP TC TW : Type*}
    (chain : CompilationChain Event Termination SP SC SW TP TC TW) :
    { N : RobustSatisfactionNotions chain //
      (∀ (m : Prefix Event Termination) (t : Trace Event Termination), N.isPrefixOf m t ↔
        match m, t with
        | .terminated events outcome, t => t = .terminated events outcome
        | .open events, .infinite stream => ∀ i : Fin events.length, events[i] = stream i
        | .open events, .terminated traceEvents _ => events <+: traceEvents
        | .open events, .diverged traceEvents => events <+: traceEvents) ∧
      (∀ (w : SW) (m : Prefix Event Termination),
        N.producesSource w m ↔ ∃ t ∈ chain.source.behavior w, N.isPrefixOf m t) ∧
      (∀ (w : TW) (m : Prefix Event Termination),
        N.producesTarget w m ↔ ∃ t ∈ chain.target.behavior w, N.isPrefixOf m t) ∧
      (∀ (w : SW) (π : Set (Trace Event Termination)),
        N.satisfiesTraceSource w π ↔ chain.source.behavior w ⊆ π) ∧
      (∀ (w : TW) (π : Set (Trace Event Termination)),
        N.satisfiesTraceTarget w π ↔ chain.target.behavior w ⊆ π) ∧
      (∀ (p : SP) (π : Set (Trace Event Termination)),
        N.robustTraceSource p π ↔
          ∀ ctx : SC, chain.source.behavior (chain.source.link ctx p) ⊆ π) ∧
      (∀ (p : TP) (π : Set (Trace Event Termination)),
        N.robustTraceTarget p π ↔
          ∀ ctx : TC, chain.target.behavior (chain.target.link ctx p) ⊆ π) ∧
      (∀ (w : SW) (H : Set (Set (Trace Event Termination))),
        N.satisfiesHyperSource w H ↔ chain.source.behavior w ∈ H) ∧
      (∀ (w : TW) (H : Set (Set (Trace Event Termination))),
        N.satisfiesHyperTarget w H ↔ chain.target.behavior w ∈ H) ∧
      (∀ (p : SP) (H : Set (Set (Trace Event Termination))),
        N.robustHyperSource p H ↔
          ∀ ctx : SC, chain.source.behavior (chain.source.link ctx p) ∈ H) ∧
      (∀ (p : TP) (H : Set (Set (Trace Event Termination))),
        N.robustHyperTarget p H ↔
          ∀ ctx : TC, chain.target.behavior (chain.target.link ctx p) ∈ H) }

end Cslib.CompilationChainRobustSatisfactionWanted
