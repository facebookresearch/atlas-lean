/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Parikh
public import Cslib.Computability.Automata.NA.Basic
public import CSLibExt.Computability.CookLevin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Parikh automata over infinite words

A transition reads one letter and adds a vector of natural numbers. A run is
checked against accepting states and a semilinear constraint on the accumulated
vectors. Reachability and Büchi acceptance can require the two tests at the
same positions or separately. The empty prefix has zero vector and the initial
state. The definitions specify languages; they do not decide acceptance.

Source: Guha, Jecker, Lehtinen and Zimmermann, *Parikh Automata over Infinite
Words*, FSTTCS 2022, §§2–3 for the models and §6 for binary encodings of
vectors, <https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40>.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Automata.ParikhOmega

variable {q a d : Nat}

/-- The `d` natural-number coordinates of an increment or a prefix sum. -/
abbrev Counts (d : Nat) := Fin d → Nat

/-- Data for a linear set: a base vector and the list of period vectors. -/
structure LinearPiece (d : Nat) where
  /-- The vector contained in the set with all coefficients zero. -/
  base : Counts d
  /-- Each period can occur with its own nonnegative integer coefficient. -/
  periods : List (Counts d)

/-- A piece denotes the base plus every combination with one coefficient per period. -/
def LinearPiece.denote (p : LinearPiece d) : Set (Counts d) :=
  {v | ∃ cs : List Nat, cs.length = p.periods.length ∧ v = p.base + Language.linComb p.periods cs}

/-- Every piece denotes a linear set in the usual sense. -/
theorem LinearPiece.isLinear (p : LinearPiece d) : Language.IsLinear p.denote :=
  ⟨p.base, p.periods, rfl⟩

/-- Interpret a finite list of linear pieces by taking the union of their sets. -/
def constraint (pieces : List (LinearPiece d)) : Set (Counts d) :=
  {v | ∃ p ∈ pieces, v ∈ p.denote}

/-- The union denoted by a list of pieces is semilinear. -/
theorem constraint_isSemilinear (pieces : List (LinearPiece d)) :
    Language.IsSemilinear (constraint pieces) := by
  classical
  let sets := pieces.toFinset.image LinearPiece.denote
  refine ⟨sets, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact p.isLinear
  · ext v
    simp [sets, constraint]

/-- A transition stores its source, input letter, increment vector, and target. -/
abbrev Transition (q a d : Nat) := Fin (q + 1) × (Fin a × Counts (d + 1)) × Fin (q + 1)

/-- Finite data for a Parikh automaton over `a` letters, with `q+1` states and
`d+1` counters. Edges are labeled by a letter and an increment from the listed
vectors. The constraint list gives a finite union of linear sets. -/
structure Automaton (q a d : Nat) where
  /-- The single initial state. -/
  initial : Fin (q + 1)
  /-- The states designated as accepting. -/
  accepting : List (Fin (q + 1))
  /-- The finite set of available increment vectors, presented as a list. -/
  weights : List (Counts (d + 1))
  /-- The finite transition relation, presented as a list of weighted edges. -/
  edges : List (Transition q a d)
  /-- Each edge increment is among the declared vectors. -/
  weights_cover : ∀ e ∈ edges, e.2.1.2 ∈ weights
  /-- The finite list of linear pieces of the constraint. -/
  pieces : List (LinearPiece (d + 1))
  /-- The constraint on accumulated vectors is semilinear. -/
  semilinear : Language.IsSemilinear (constraint pieces) := constraint_isSemilinear pieces

/-- The transition system over letter–increment pairs with its initial and accepting states. -/
def Automaton.toFinAcc (A : Automaton q a d) :
    NA.FinAcc (Fin (q + 1)) (Fin a × Counts (d + 1)) where
  Tr s label t := (s, label, t) ∈ A.edges
  start := {A.initial}
  accept := {s | s ∈ A.accepting}

/-- From any state and input letter, at most one pair of increment and target is possible.
Uniqueness is in the input letter alone, not in the already weighted label. -/
def Automaton.Deterministic (A : Automaton q a d) : Prop :=
  ∀ s c v w t u, (s, (c, v), t) ∈ A.edges → (s, (c, w), u) ∈ A.edges → v = w ∧ t = u

/-- The sum of increments at positions strictly before `n`; the empty prefix has sum zero. -/
def prefixSum (vs : Nat → Counts d) : Nat → Counts d
  | 0 => 0
  | n + 1 => prefixSum vs n + vs n

/-- The prefix sum is the finite sum of the first `n` increment vectors. -/
theorem prefixSum_eq_sum_range (vs : Nat → Counts d) (n : Nat) :
    prefixSum vs n = ∑ i ∈ Finset.range n, vs i := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [prefixSum, Finset.sum_range_succ, ih]

/-- A run starts at the initial state and follows an edge for every letter and chosen increment. -/
def Automaton.IsRun (A : Automaton q a d) (word : Nat → Fin a)
    (vs : Nat → Counts (d + 1)) (ss : Nat → Fin (q + 1)) : Prop :=
  A.toFinAcc.toNA.Run (fun i => (word i, vs i)) ss

/-- Six acceptance conditions for Parikh automata on infinite runs. -/
inductive Acceptance where
  | safety
  | syncReach
  | asyncReach
  | syncBuchi
  | asyncBuchi
  | coBuchi
  deriving DecidableEq

/-- Apply an acceptance condition to the state and prefix-sum tests at each position.
Synchronous cases use one common index for both tests. -/
def Acceptance.Holds (p c : Nat → Prop) : Acceptance → Prop
  | .safety => ∀ n, p n ∧ c n
  | .syncReach => ∃ n, p n ∧ c n
  | .asyncReach => (∃ n, p n) ∧ (∃ n, c n)
  | .syncBuchi => ∃ᶠ n in Filter.atTop, p n ∧ c n
  | .asyncBuchi => (∃ᶠ n in Filter.atTop, p n) ∧ ∃ᶠ n in Filter.atTop, c n
  | .coBuchi => ∀ᶠ n in Filter.atTop, p n ∧ c n

/-- An infinite word is accepted when it has a run whose state and prefix-sum tests
satisfy the chosen condition. Both tests refer to the same run. -/
def Automaton.Accepts (A : Automaton q a d) (mode : Acceptance) (word : Nat → Fin a) : Prop :=
  ∃ (vs : Nat → Counts (d + 1)) (ss : Nat → Fin (q + 1)),
    A.IsRun word vs ss ∧
      mode.Holds (fun n => ss n ∈ A.accepting) (fun n => prefixSum vs n ∈ constraint A.pieces)

/-- A common successful position supplies each separate reachability witness. -/
theorem syncReach_imp_asyncReach {p c : Nat → Prop} (h : Acceptance.syncReach.Holds p c) :
    Acceptance.asyncReach.Holds p c := by
  obtain ⟨n, hp, hc⟩ := h
  exact ⟨⟨n, hp⟩, ⟨n, hc⟩⟩

/-- If both tests succeed together arbitrarily far along the run, each test does so separately. -/
theorem syncBuchi_imp_asyncBuchi {p c : Nat → Prop} (h : Acceptance.syncBuchi.Holds p c) :
    Acceptance.asyncBuchi.Holds p c :=
  ⟨h.mono fun _ hn => hn.1, h.mono fun _ hn => hn.2⟩

/-- Co-Büchi's two conditions may be checked at separate cutoffs: the later one works for both. -/
theorem coBuchi_iff {p c : Nat → Prop} :
    Acceptance.coBuchi.Holds p c ↔ (∀ᶠ n in Filter.atTop, p n) ∧ ∀ᶠ n in Filter.atTop, c n :=
  Filter.eventually_and

open Cslib.CookLevin (encodeNatPrefix)

namespace Binary

/-- Write the list length, then each encoded entry in order, with no added entry delimiters. -/
def list {β : Type} (enc : β → List Bool) (xs : List β) : List Bool :=
  encodeNatPrefix xs.length ++ xs.flatMap enc

/-- Write a vector's coordinates in index order; the dimension is known from the header. -/
def counts (v : Counts d) : List Bool := (List.ofFn v).flatMap encodeNatPrefix

/-- Write the base vector and the list of periods of one linear piece. -/
def piece (p : LinearPiece d) : List Bool := counts p.base ++ list counts p.periods

/-- Write the source, letter, vector and target of a transition. -/
def transition (e : Transition q a d) : List Bool :=
  encodeNatPrefix e.1.val ++ encodeNatPrefix e.2.1.1.val ++
    counts e.2.1.2 ++ encodeNatPrefix e.2.2.val

end Binary

/-- Encode the state count, alphabet size, dimension, and initial state, followed
by the lists of accepting states, increments, edges and linear pieces. Each
coordinate, count and index has a delimited binary payload. -/
def Automaton.encode (A : Automaton q a d) : List Bool :=
  encodeNatPrefix (q + 1) ++ encodeNatPrefix a ++ encodeNatPrefix (d + 1) ++
    encodeNatPrefix A.initial.val ++ Binary.list (fun i => encodeNatPrefix i.val) A.accepting ++
    Binary.list Binary.counts A.weights ++ Binary.list Binary.transition A.edges ++
    Binary.list Binary.piece A.pieces

end Cslib.Automata.ParikhOmega
