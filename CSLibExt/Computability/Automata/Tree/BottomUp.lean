/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Unification.Ranked

import Mathlib.Basic.Finite.Sigma

/-!
# Bottom-up finite tree automata

The ranked alphabet of `L` is its arity-tagged family of function symbols; relation symbols
are irrelevant. A ground term is an existing `L.Term Empty`, and its positions distinguish the
root and positions in each of its ordered children. A bottom-up run labels every position with
a state and must obey a transition at each node, including the nullary nodes. Determinism makes
such a labeling unique if it exists; it does not require a transition to exist.

## References

* Hubert Comon, Max Dauchet, Rémi Gilleron, Florent Jacquemard, Denis Lugiez, Christof Löding,
  Sophie Tison and Marc Tommasi, *Tree Automata Techniques and Applications* (2008), §1.1
  (NFTA, runs, recognizable languages, DFTA), <https://inria.hal.science/hal-03367725>.
  The formalization does not require a nullary symbol: an alphabet without one has no ground
  terms.
-/

@[expose] public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

/-- **Finiteness of a bounded ranked alphabet.** If each arity has finitely many symbols and
every symbol has arity less than `k`, the whole arity-tagged alphabet is finite. -/
theorem finite_ranked_symbols_of_arity_lt (L : Language) (k : ℕ)
    [∀ n, Finite (L.Functions n)] (h : ∀ ⦃n : ℕ⦄, L.Functions n → n < k) :
    Finite (Symbol L) := by
  let includeSymbol : (Σ n : Fin k, L.Functions n.val) → Symbol L :=
    fun ⟨n, f⟩ ↦ ⟨n.val, f⟩
  apply Finite.of_surjective includeSymbol
  rintro ⟨n, f⟩
  exact ⟨⟨⟨n, h f⟩, f⟩, rfl⟩

/-- **Position in a ranked ground term.** A position is the root or a position in the child
selected by an index `i : Fin n` of an `n`-ary function symbol. Indices start at zero. Thus this
encodes valid paths from the root, with a separate copy of a subtree's positions for each of
its occurrences. -/
inductive GroundTreePosition {L : Language} : L.Term Empty → Type where
  | root {t : L.Term Empty} : GroundTreePosition t
  | child {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term Empty} (i : Fin n)
      (p : GroundTreePosition (ts i)) : GroundTreePosition (.func f ts)

/-- **Bottom-up finite tree automaton.** Over the finite ranked alphabet of function symbols
of `L`, the automaton has a finite state type `Q`, a set of final states, and a transition
relation. A transition on an `n`-ary symbol takes an ordered `n`-tuple of child states and a
candidate parent state. For a nullary symbol the tuple is empty. Finiteness of the alphabet
and of `Q` makes the rule set finite. No start state or totality is imposed. See Comon et al.,
*Tree Automata Techniques and Applications*, §1.1. -/
structure BottomUpTreeAutomaton (L : Language) (Q : Type*) [Finite (Symbol L)] [Finite Q] where
  /-- The set of final states. -/
  final : Set Q
  /-- The allowed transitions, taking child states in the symbol's argument order. -/
  step : ∀ {n : ℕ}, L.Functions n → (Fin n → Q) → Q → Prop

namespace BottomUpTreeAutomaton

variable {L : Language} {Q : Type*} [Finite (Symbol L)] [Finite Q]

/-- **Run on a ranked ground term.** A labeling of all positions of the ground term by
states of the finite automaton is a run if every node obeys a rule: the rule uses the node's
symbol, the ordered labels of its immediate children, and its own label. The root and the
nullary nodes are subject to the same condition. See Comon et al., *Tree Automata Techniques
and Applications*, §1.1. -/
def IsRun (A : BottomUpTreeAutomaton L Q) :
    (t : L.Term Empty) → (GroundTreePosition t → Q) → Prop
  | .var x, _ => nomatch x
  | .func f ts, r =>
    A.step f (fun i ↦ r (.child i .root)) (r .root) ∧
      ∀ i, A.IsRun (ts i) (fun p ↦ r (.child i p))

/-- **Language of a bottom-up finite tree automaton.** A ground term is in the language
exactly when it has a successful run: a valid labeling whose root is labeled by a final state.
See Comon et al., *Tree Automata Techniques and Applications*, §1.1. -/
def language (A : BottomUpTreeAutomaton L Q) : Set (L.Term Empty) :=
  {t | ∃ r, A.IsRun t r ∧ r .root ∈ A.final}

/-- **Recognizable tree language.** Over a finite ranked alphabet, a set of ground terms
is recognizable if it equals the language of some bottom-up automaton with finitely many states.
See Comon et al., *Tree Automata Techniques and Applications*, §1.1. -/
def IsRecognizable (K : Set (L.Term Empty)) : Prop :=
  ∃ (S : Type) (_ : Finite S) (A : BottomUpTreeAutomaton L S), A.language = K

/-- **Determinism of a bottom-up finite tree automaton.** For any function symbol and any
ordered tuple of child states, at most one parent state is allowed, including for the empty tuple
of a nullary symbol. Missing transitions are permitted. See Comon et al., *Tree Automata
Techniques and Applications*, §1.1. -/
def Deterministic (A : BottomUpTreeAutomaton L Q) : Prop :=
  ∀ ⦃n : ℕ⦄ (f : L.Functions n) (qs : Fin n → Q),
    ∀ ⦃q q' : Q⦄, A.step f qs q → A.step f qs q' → q = q'

/-- **Root states of runs.** An application has a run with prescribed root state `q` exactly
when each child has a run with its prescribed child state and the resulting ordered child states
admit a transition to `q`. At a nullary node only its rule is needed. -/
theorem exists_run_func_iff (A : BottomUpTreeAutomaton L Q) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term Empty) (q : Q) :
    (∃ r, A.IsRun (.func f ts) r ∧ r .root = q) ↔
      ∃ qs : Fin n → Q, A.step f qs q ∧ ∀ i, ∃ r, A.IsRun (ts i) r ∧ r .root = qs i := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, hr.1, fun i ↦ ⟨_, hr.2 i, rfl⟩⟩
  · rintro ⟨qs, hstep, hchild⟩
    classical
    choose rs hrs hroot using hchild
    let r : GroundTreePosition (.func f ts) → Q
      | .root => q
      | .child i p => rs i p
    refine ⟨r, ⟨?_, hrs⟩, rfl⟩
    change A.step f (fun i ↦ rs i .root) q
    simpa only [hroot] using hstep

/-- **Acceptance through an accepting root state.** A term belongs to the language exactly when
some final state is the root state of a run on the term. -/
theorem mem_language_iff (A : BottomUpTreeAutomaton L Q) (t : L.Term Empty) :
    t ∈ A.language ↔ ∃ q ∈ A.final, ∃ r, A.IsRun t r ∧ r .root = q := by
  constructor
  · rintro ⟨r, hr, hf⟩
    exact ⟨r .root, hf, r, hr, rfl⟩
  · rintro ⟨_, hf, r, hr, rfl⟩
    exact ⟨r, hr, hf⟩

/-- **Recognition by a finite tree automaton.** Its language is recognizable. -/
theorem isRecognizable_language {S : Type} [Finite S] (A : BottomUpTreeAutomaton L S) :
    IsRecognizable A.language :=
  ⟨S, inferInstance, A, rfl⟩

/-- **Determinism and target fibers.** A finite bottom-up automaton is deterministic exactly
when, for each ranked symbol and ordered child-state tuple, the subtype of possible parent
states is subsingleton. The subtype may be empty. -/
theorem deterministic_iff_subsingleton_targets (A : BottomUpTreeAutomaton L Q) :
    A.Deterministic ↔ ∀ ⦃n : ℕ⦄ (f : L.Functions n) (qs : Fin n → Q),
      Subsingleton {q // A.step f qs q} := by
  constructor
  · intro h n f qs
    exact ⟨fun q q' ↦ Subtype.ext (h f qs q.property q'.property)⟩
  · intro h n f qs q q' hq hq'
    exact congrArg Subtype.val ((h f qs).elim ⟨q, hq⟩ ⟨q', hq'⟩)

/-- **Uniqueness of deterministic bottom-up runs.** For a deterministic bottom-up finite tree
automaton, two runs on the same ground term agree at every position, whether or not the root
is final. See Comon et al., *Tree Automata Techniques and Applications*, §1.1. -/
theorem Deterministic.run_unique {A : BottomUpTreeAutomaton L Q} (hA : A.Deterministic)
    {t : L.Term Empty} {r s : GroundTreePosition t → Q} (hr : A.IsRun t r) (hs : A.IsRun t s) :
    r = s := by
  induction t with
  | var x => exact Empty.elim x
  | func f ts ih =>
    have hc : ∀ i, (fun p ↦ r (.child (f := f) i p)) = (fun p ↦ s (.child (f := f) i p)) :=
      fun i ↦ ih i (hr.2 i) (hs.2 i)
    have hq : (fun i ↦ r (.child i .root)) = (fun i ↦ s (.child i .root)) :=
      funext fun i ↦ congrFun (hc i) .root
    have targets := (deterministic_iff_subsingleton_targets A).mp hA f
      (fun i ↦ s (.child i .root))
    have hroot : r .root = s .root := congrArg Subtype.val
      (targets.elim ⟨r .root, hq ▸ hr.1⟩ ⟨s .root, hs.1⟩)
    funext p
    cases p with
    | root => exact hroot
    | child i p => exact congrFun (hc i) p

end BottomUpTreeAutomaton

end Cslib.Automata
