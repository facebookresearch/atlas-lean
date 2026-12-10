/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic

/-!
# Synchronous transducers and their state actions

A synchronous transition reads and emits one letter of the same alphabet. A transition relation need
not be deterministic; a deterministic one is represented by a table of optional steps. There is no
designated initial state. A complete table has a Mealy machine for any choice of initial state.
The table API does not require finiteness; finite presentations are used in `IsAutomatonAlgebra`.

## References

* Daniele D’Angeli, Emanuele Rodaro and Jan Philipp Wächter, *Automaton semigroups and groups:
  on the undecidability of problems related to freeness and finiteness*, Israel Journal of
  Mathematics 237 (2020), 15–52, §2, https://doi.org/10.1007/s11856-020-1972-5.
-/

@[expose] public section

namespace Cslib.Automata

/-- **Synchronous transition relation.** The arguments of `R q a b p` are the source state,
input letter, output letter and target state, in that order. Input and output use the same alphabet.
No finiteness or uniqueness is imposed on the relation. -/
abbrev SynchronousTransition (Q A : Type*) := Q → A → A → Q → Prop

namespace SynchronousTransition

variable {Q A : Type*}

/-- **Inverse transition relation.** Exchange the input and output labels without reversing
the direction of an edge. -/
def inverse (R : SynchronousTransition Q A) : SynchronousTransition Q A :=
  fun q a b p => R q b a p

/-- **Deterministic transitions.** Fixing a source and an input allows at most one pair
of target and output. -/
def Deterministic (R : SynchronousTransition Q A) : Prop :=
  ∀ q a, {s : Q × A | R q a s.2 s.1}.Subsingleton

/-- **Complete transitions.** For each source and input there is at least one pair of target
and output. -/
def Complete (R : SynchronousTransition Q A) : Prop :=
  ∀ q a, ∃ b p, R q a b p

/-- **Reversible transitions.** Fixing an input and a target allows at most one pair of source
and output. -/
def Reversible (R : SynchronousTransition Q A) : Prop :=
  ∀ a p, {s : Q × A | R s.1 a s.2 p}.Subsingleton

/-- **Inverse-deterministic transitions.** The relation with input and output exchanged is
deterministic. -/
def InverseDeterministic (R : SynchronousTransition Q A) : Prop :=
  R.inverse.Deterministic

/-- **Bi-deterministic transitions.** Both the relation and its input/output-swapped relation
are deterministic. -/
def BiDeterministic (R : SynchronousTransition Q A) : Prop :=
  R.Deterministic ∧ R.InverseDeterministic

/-- **Bi-reversible transitions.** Both the relation and its input/output-swapped relation
are reversible, whether or not they are deterministic. -/
def BiReversible (R : SynchronousTransition Q A) : Prop :=
  R.Reversible ∧ R.inverse.Reversible

/-- **Inverse transitions.** An edge of the inverse is the original edge with the two letter
labels exchanged. -/
theorem inverse_apply_iff (R : SynchronousTransition Q A) (q : Q) (a b : A) (p : Q) :
    R.inverse q a b p ↔ R q b a p :=
  Iff.rfl

/-- **Testing inverse determinism.** Two transitions with the same source and output have
the same input and target exactly when the relation is inverse-deterministic. -/
theorem inverseDeterministic_iff (R : SynchronousTransition Q A) :
    R.InverseDeterministic ↔
      ∀ q a a' b p p', R q a b p → R q a' b p' → a = a' ∧ p = p' := by
  constructor
  · intro h q a a' b p p' ha ha'
    have e : (p, a) = (p', a') := h q b ha ha'
    exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
  · rintro h q b ⟨p, a⟩ ha ⟨p', a'⟩ ha'
    obtain ⟨rfl, rfl⟩ := h q a a' b p p' ha ha'
    rfl

/-- **Testing reversibility.** A relation is reversible exactly when two transitions with the
same input and target have the same source and output. -/
theorem reversible_iff (R : SynchronousTransition Q A) :
    R.Reversible ↔
      ∀ q q' a b b' p, R q a b p → R q' a b' p → q = q' ∧ b = b' := by
  constructor
  · intro h q q' a b b' p hb hb'
    have e : (q, b) = (q', b') := h a p hb hb'
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro h a p ⟨q, b⟩ hb ⟨q', b'⟩ hb'
    obtain ⟨rfl, rfl⟩ := h q q' a b b' p hb hb'
    rfl

/-- **Testing bi-determinism.** Bi-determinism is equivalent to determinism and
inverse-determinism. -/
theorem biDeterministic_iff (R : SynchronousTransition Q A) :
    R.BiDeterministic ↔ R.Deterministic ∧ R.InverseDeterministic :=
  Iff.rfl

/-- **Testing bi-reversibility.** Bi-reversibility is equivalent to reversibility of both
orientations of the input/output labels. -/
theorem biReversible_iff (R : SynchronousTransition Q A) :
    R.BiReversible ↔ R.Reversible ∧ R.inverse.Reversible :=
  Iff.rfl

end SynchronousTransition

/-- **Deterministic synchronous transducer (S-automaton).** For each state and input the table
contains either no step or exactly one successor state and output letter. No initial state is
specified, and the types of states and letters need not be finite for this table API. -/
structure SynchronousAutomaton (Q A : Type*) where
  /-- The optional pair of successor state and output letter at a given state and input letter. -/
  step : Q → A → Option (Q × A)

namespace SynchronousAutomaton

variable {Q A : Type*} (T : SynchronousAutomaton Q A)

/-- **Transition relation of a table.** There is an edge precisely when the step returns its
successor state and output letter. -/
def transition : SynchronousTransition Q A :=
  fun q a b p => T.step q a = some (p, b)

/-- **Testing a table edge.** The edge from `q` to `p` labelled by input `a` and output `b`
exists exactly when the table returns `(p, b)` on `(q, a)`. -/
theorem transition_iff (q : Q) (a b : A) (p : Q) :
    T.transition q a b p ↔ T.step q a = some (p, b) :=
  Iff.rfl

/-- **Determinism of a table.** A table has at most one outgoing transition at any given state
and input letter. -/
theorem deterministic : T.transition.Deterministic := by
  intro q a s hs t ht
  exact Option.some.inj (hs.symm.trans ht)

/-- **Representation of deterministic relations.** A synchronous relation is deterministic
exactly when it is the transition relation of an optional step table. -/
theorem deterministic_iff_exists_table (R : SynchronousTransition Q A) :
    R.Deterministic ↔ ∃ U : SynchronousAutomaton Q A, U.transition = R := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · let U : SynchronousAutomaton Q A := ⟨fun q a =>
      if h : ∃ s : Q × A, R q a s.2 s.1 then some h.choose else none⟩
    refine ⟨U, ?_⟩
    funext q a b p
    apply propext
    change (if h : ∃ s : Q × A, R q a s.2 s.1 then some h.choose else none) =
      some (p, b) ↔ R q a b p
    split
    · rename_i hs
      constructor
      · intro e
        have he := Option.some.inj e
        simpa only [he] using hs.choose_spec
      · intro hb
        exact congrArg some (h q a hs.choose_spec hb)
    · rename_i hs
      constructor
      · intro e
        cases e
      · exact fun hb => (hs ⟨(p, b), hb⟩).elim
  · rintro ⟨U, rfl⟩
    exact U.deterministic

/-- **Testing completeness of a table.** Its relation is complete exactly when none of its
entries are missing. -/
theorem complete_iff : T.transition.Complete ↔ ∀ q a, T.step q a ≠ none := by
  constructor
  · intro h q a hn
    obtain ⟨b, p, hp⟩ := h q a
    rw [T.transition_iff, hn] at hp
    contradiction
  · intro h q a
    cases hs : T.step q a with
    | none => exact (h q a hs).elim
    | some s => exact ⟨s.2, s.1, hs⟩

/-- **Output of a partial synchronous run.** From state `q`, the empty word is sent to the
empty word. On input `a :: w`, emit the letter of the step at `(q, a)` followed by the output
of the run on `w` from its successor state. If any required step is missing, return `none`. -/
def runOut (T : SynchronousAutomaton Q A) (q : Q) : List A → Option (List A)
  | [] => some []
  | a :: w => (T.step q a).bind fun (p, b) => (runOut T p w).map (b :: ·)

/-- **Empty input to a state.** The empty word has defined output equal to the empty word. -/
@[simp] theorem runOut_nil (q : Q) : T.runOut q [] = some [] :=
  rfl

/-- **Nonempty input to a state.** Use its first step and then the run from the successor,
propagating failure from either. -/
theorem runOut_cons (q : Q) (a : A) (w : List A) :
    T.runOut q (a :: w) = (T.step q a).bind fun (p, b) => (T.runOut p w).map (b :: ·) :=
  rfl

/-- **Defined outputs of nonempty inputs.** To output `y` on `a :: w`, a state must take a
step emitting `b` to a successor that outputs `z` on `w`, with `y = b :: z`. -/
theorem runOut_cons_eq_some_iff (q : Q) (a : A) (w y : List A) :
    T.runOut q (a :: w) = some y ↔
      ∃ p b z, T.transition q a b p ∧ T.runOut p w = some z ∧ y = b :: z := by
  rw [runOut_cons]
  simp only [transition, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists]
  constructor
  · rintro ⟨p, b, hp, z, hz, rfl⟩
    exact ⟨p, b, z, hp, hz, rfl⟩
  · rintro ⟨p, b, z, hp, hz, rfl⟩
    exact ⟨p, b, hp, z, hz, rfl⟩

/-- **Length preservation.** A defined state output has the same length as its input. -/
theorem runOut_length {q : Q} {w y : List A} (h : T.runOut q w = some y) :
    y.length = w.length := by
  induction w generalizing q y with
  | nil => simp_all
  | cons a w ih =>
    obtain ⟨p, b, z, _, hz, rfl⟩ := (T.runOut_cons_eq_some_iff q a w y).mp h
    simp [ih hz]

/-- **Prefix compatibility.** If `u` is a prefix of `w` and the state output on `w` is `y`,
the state output on `u` is defined and is a prefix of `y`. -/
theorem runOut_prefix {q : Q} {u w y : List A} (hu : u <+: w)
    (h : T.runOut q w = some y) : ∃ z, T.runOut q u = some z ∧ z <+: y := by
  obtain ⟨v, rfl⟩ := hu
  induction u generalizing q y with
  | nil => exact ⟨[], T.runOut_nil q, List.nil_prefix⟩
  | cons a u ih =>
    obtain ⟨p, b, z, hp, hz, rfl⟩ := (T.runOut_cons_eq_some_iff q a (u ++ v) y).mp h
    obtain ⟨z', h', t, ht⟩ := ih hz
    exact ⟨b :: z', (T.runOut_cons_eq_some_iff q a u _).mpr ⟨p, b, z', hp, h', rfl⟩,
      t, congrArg (b :: ·) ht⟩

/-- **Mealy machine of a complete table.** Use the table's unique step at each state and
letter, and use the supplied start state. -/
noncomputable def toMealy (h : T.transition.Complete) (start : Q) : MealyMachine Q A A where
  step q a := (T.step q a).get (by
    cases hs : T.step q a with
    | none => exact ((T.complete_iff.mp h) q a hs).elim
    | some _ => rfl)
  start := start

/-- **Preservation of steps by the Mealy machine.** Its total step is the same step
as that of the complete table, without the `Option` wrapper. -/
theorem toMealy_step (h : T.transition.Complete) (start q : Q) (a : A) :
    some ((T.toMealy h start).step q a) = T.step q a :=
  Option.some_get _

/-- **Agreement with a Mealy machine.** If a Mealy machine has the same steps as the partial
table (all steps being present), their outputs agree on every input word from every state,
regardless of the Mealy start state. -/
theorem runOut_eq_some_mealy (M : MealyMachine Q A A)
    (h : ∀ q a, T.step q a = some (M.step q a)) (q : Q) (w : List A) :
    T.runOut q w = some (M.runOut q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [runOut_cons, MealyMachine.runOut_cons, h]
    exact congrArg (fun z => z.map ((M.step q a).2 :: ·)) (ih (M.step q a).1)

/-- **Completeness and Mealy representation.** For a nonempty state type, the table is
complete exactly when a Mealy machine on those states and that alphabet has the same steps. -/
theorem complete_iff_exists_mealy [Nonempty Q] :
    T.transition.Complete ↔ ∃ M : MealyMachine Q A A, ∀ q a, T.step q a = some (M.step q a) :=
  ⟨fun h => ⟨T.toMealy h (Classical.choice ‹Nonempty Q›), fun q a => (T.toMealy_step h _ q a).symm⟩,
    fun ⟨M, hM⟩ => T.complete_iff.mpr fun q a => by rw [hM]; exact Option.some_ne_none _⟩

/-- **Totality of the word actions.** The table is complete exactly when all state outputs
are defined on all finite words. -/
theorem complete_iff_runOut_ne_none : T.transition.Complete ↔ ∀ q w, T.runOut q w ≠ none := by
  constructor
  · intro h q w
    rw [T.runOut_eq_some_mealy (T.toMealy h q) (fun p a => (T.toMealy_step h q p a).symm)]
    exact Option.some_ne_none _
  · intro h
    apply T.complete_iff.mpr
    intro q a hs
    exact h q [a] (by rw [runOut_cons, hs]; rfl)

/-- **State action as an endomorphism.** On a word wrapped in `some`, use the partial state
output; send `none` to `none`. Endomorphism multiplication composes these actions with the
right factor applied first, so a failure in either factor propagates. -/
def stateAction (q : Q) : Function.End (Option (List A)) :=
  fun w => w.bind (T.runOut q)

/-- **Application of a state action.** It binds the optional input to the run from that state. -/
theorem stateAction_apply (q : Q) (w : Option (List A)) :
    T.stateAction q w = w.bind (T.runOut q) :=
  rfl

/-- **Semigroup generated by a table.** Take the subsemigroup closure of all state actions
under composition; only nonempty products are required. -/
def generatedSemigroup : Subsemigroup (Function.End (Option (List A))) :=
  Subsemigroup.closure (Set.range T.stateAction)

/-- **Monoid generated by a table.** Take the submonoid closure of all state actions under
composition, including the identity as the empty product. -/
def generatedMonoid : Submonoid (Function.End (Option (List A))) :=
  Submonoid.closure (Set.range T.stateAction)

/-- **Semigroup closure rule.** The generated semigroup is contained in a subsemigroup
exactly when that subsemigroup contains every state action. -/
theorem generatedSemigroup_le_iff (S : Subsemigroup (Function.End (Option (List A)))) :
    T.generatedSemigroup ≤ S ↔ ∀ q, T.stateAction q ∈ S :=
  Subsemigroup.closure_le.trans Set.range_subset_iff

/-- **Monoid closure rule.** The generated monoid is contained in a submonoid exactly when
that submonoid contains every state action. -/
theorem generatedMonoid_le_iff (S : Submonoid (Function.End (Option (List A)))) :
    T.generatedMonoid ≤ S ↔ ∀ q, T.stateAction q ∈ S :=
  Submonoid.closure_le.trans Set.range_subset_iff

/-- **Inclusion in the generated monoid.** Every nonempty product of state actions also
belongs to the generated monoid. -/
theorem generatedSemigroup_le_generatedMonoid :
    T.generatedSemigroup ≤ T.generatedMonoid.toSubsemigroup :=
  (T.generatedSemigroup_le_iff _).mpr fun q => (T.generatedMonoid_le_iff _).mp le_rfl q

/-- **Totality in the generated monoid.** In a complete table, every element of the generated
monoid is defined on every finite word.

By `generatedSemigroup_le_generatedMonoid`, this also applies to the generated semigroup. -/
theorem generatedMonoid_apply_ne_none (h : T.transition.Complete)
    {f : Function.End (Option (List A))} (hf : f ∈ T.generatedMonoid) (w : List A) :
    f (some w) ≠ none := by
  let total : Submonoid (Function.End (Option (List A))) :=
    { carrier := {g | ∀ w, g (some w) ≠ none}
      one_mem' := fun w => Option.some_ne_none w
      mul_mem' := by
        intro g k hg hk w
        change g (k (some w)) ≠ none
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hk w)
        rw [hv]
        exact hg v }
  refine (T.generatedMonoid_le_iff total).mpr (fun q w => ?_) hf w
  rw [stateAction_apply, Option.bind_some]
  exact T.complete_iff_runOut_ne_none.mp h q w

end SynchronousAutomaton
end Cslib.Automata
