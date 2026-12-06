/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational.Words
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Computability.Primrec.List

/-!
# Infinitary rational relations and ω-rational functions

A finite table presents an ordinary CSLib Büchi automaton. With labels that are pairs of
finite words, an accepting path realizes a pair of infinite words only if its labels spell
both words. Neither tape has to advance at each step. State names are natural numbers; only
those occurring in the description are states. The ambient alphabet types need not themselves
be finite: a finite table uses only finitely many letters on either tape, in particular giving
the standard model for any prescribed finite alphabets.

Source: O. Finkel, “Three applications to rational relations of the high undecidability of the
infinite Post correspondence problem in a regular ω-language”, *Int. J. Found. Comput. Sci.*
23 (2012), 1481–1497, Definition 4.1 and §4.2, <https://arxiv.org/abs/1107.5886v1>.
-/

@[expose] public section

namespace Cslib.Automata

/-- A finite table for a Büchi automaton with one initial state. Lists describe sets of
final states and transitions; repeated entries do not create additional transitions. -/
structure BuchiTable (L : Type*) where
  /-- Name of the initial state. -/
  initial : ℕ
  /-- Names of the accepting states. -/
  finalStates : List ℕ
  /-- Each edge gives its source, label, and target. -/
  edges : List (ℕ × L × ℕ)

namespace BuchiTable

instance {L : Type*} [Primcodable L] : Primcodable (BuchiTable L) :=
  Primcodable.ofEquiv (ℕ × List ℕ × List (ℕ × L × ℕ))
    { toFun := fun t => (t.initial, t.finalStates, t.edges)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Exactly the state names mentioned by the table. -/
def states {L : Type*} (t : BuchiTable L) : Finset ℕ :=
  (t.initial :: (t.finalStates ++ t.edges.map Prod.fst ++ t.edges.map (fun e => e.2.2))).toFinset

/-- The Büchi automaton of the table: its states are the state names the table mentions, its
start state is the one named `initial`, its accepting states are those named in `finalStates`,
and it moves from `p` to `q` on the label `l` exactly when `(p, l, q)` is an edge. -/
def toBuchi {L : Type*} (t : BuchiTable L) : NA.Buchi (↥t.states) L where
  start := {q | q.val = t.initial}
  accept := {q | q.val ∈ t.finalStates}
  Tr p l q := (p.val, l, q.val) ∈ t.edges

/-- The initial state exists even for an empty transition table and is unique. -/
theorem existsUnique_start {L : Type*} (t : BuchiTable L) : ∃! q, q ∈ t.toBuchi.start := by
  refine ⟨⟨t.initial, by simp [states]⟩, rfl, fun q h => Subtype.ext h⟩

end BuchiTable

/-- A two-tape Büchi transducer: the two finite words on an edge are independent and may
both be empty. -/
abbrev BuchiTransducer (A B : Type*) := BuchiTable (List A × List B)

namespace BuchiTransducer

/-- Pairs spelled on the two tapes of the same successful infinite computation. The Büchi
condition on the finite state set means that some accepting state recurs infinitely often. -/
def Realizes {A B : Type*} (t : BuchiTransducer A B) (x : ωSequence A) (y : ωSequence B) : Prop :=
  ∃ labels : ωSequence (List A × List B), ωAcceptor.Accepts t.toBuchi labels ∧
    (labels.map Prod.fst).Spells x ∧ (labels.map Prod.snd).Spells y

/-- For finite alphabets `A` and `B`, an infinitary rational relation is one realized by some
finite two-tape Büchi transducer. -/
def IsInfinitaryRational {A B : Type*} [Finite A] [Finite B]
    (r : ωSequence A → ωSequence B → Prop) : Prop :=
  ∃ t : BuchiTransducer A B, ∀ x y, r x y ↔ t.Realizes x y

/-- A partial function on infinite words is ω-rational if its entire graph (including its
specified domain) is an infinitary rational relation. -/
def IsOmegaRational {A B : Type*} [Finite A] [Finite B] {d : Set (ωSequence A)}
    (f : d → ωSequence B) : Prop :=
  IsInfinitaryRational (fun x y => ∃ hx : x ∈ d, f ⟨x, hx⟩ = y)

/-- The domain consists of the infinite inputs that occur in a realized pair. -/
def domain {A B : Type*} (t : BuchiTransducer A B) : Set (ωSequence A) :=
  {x | ∃ y, t.Realizes x y}

/-- The image consists of the infinite outputs that occur in a realized pair. -/
def image {A B : Type*} (t : BuchiTransducer A B) : Set (ωSequence B) :=
  {y | ∃ x, t.Realizes x y}

/-- Functionality asks for at most one output per input, not for a unique run or a total map. -/
def Functional {A B : Type*} (t : BuchiTransducer A B) : Prop :=
  ∀ ⦃x y z⦄, t.Realizes x y → t.Realizes x z → y = z

/-- The partial function of a functional transducer, defined on its domain: it sends each input
of the domain to its unique output. -/
noncomputable def value {A B : Type*} (t : BuchiTransducer A B) (_ : t.Functional)
    (x : t.domain) : ωSequence B := Classical.choose x.property

/-- The graph of the partial function is exactly the relation on its domain. -/
theorem value_eq_iff {A B : Type*} {t : BuchiTransducer A B} (h : t.Functional)
    (x : t.domain) (y : ωSequence B) : t.value h x = y ↔ t.Realizes x.val y := by
  have hreal : t.Realizes x.val (t.value h x) := Classical.choose_spec x.property
  exact ⟨fun e => e ▸ hreal, fun hy => h hreal hy⟩

/-- The function extracted from a functional transducer on finite alphabets is ω-rational. -/
theorem isOmegaRational_value {A B : Type*} [Finite A] [Finite B]
    (t : BuchiTransducer A B) (h : t.Functional) : IsOmegaRational (t.value h) := by
  refine ⟨t, fun x y => ?_⟩
  constructor
  · rintro ⟨hx, he⟩
    exact (value_eq_iff h ⟨x, hx⟩ y).mp he
  · intro hxy
    have hx : x ∈ t.domain := ⟨y, hxy⟩
    exact ⟨hx, (value_eq_iff h ⟨x, hx⟩ y).mpr hxy⟩

/-- Points of continuity, in the ambient input space. The function itself has the subspace
topology on its domain: inputs outside the domain never enter the continuity test. The space of
infinite words has the product topology of discrete letters, equivalently the prefix-metric
topology. -/
def continuitySet {A B : Type*} (t : BuchiTransducer A B) (h : t.Functional) : Set (ωSequence A) :=
  Subtype.val '' {x : t.domain | ContinuousAt (t.value h) x}

/-- Global continuity of the ω-rational function means continuity at every point of its domain. -/
theorem continuitySet_eq_domain_iff {A B : Type*} (t : BuchiTransducer A B) (h : t.Functional) :
    t.continuitySet h = t.domain ↔ Continuous (t.value h) := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro eq x
    have hx : x.val ∈ t.continuitySet h := eq.symm ▸ x.property
    obtain ⟨y, hy, he⟩ := hx
    exact Subtype.ext he ▸ hy
  · intro hc
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, hc _, rfl⟩

end BuchiTransducer
end Cslib.Automata
