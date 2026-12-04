/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame

/-!
# Perfect recall in finite extensive-form games

The *personal trace* of player `i` along a terminal history lists, in order, the information
sets of `i` met on the path from the root together with the action chosen there. Chance moves
and the moves of other players are not recorded, so different hidden histories can share one
trace. Every decision occurrence lies on the path of some terminal history (when action types
are nonempty), and the part of the trace before that occurrence is the player's own past at it.

Player `i` has perfect recall when every occurrence of one information set has the same own
past: whenever two traces (possibly of the same terminal history) meet `h`, their prefixes
before `h` agree. We record the unique such prefix as `ownPrefix` and derive that no
information set of `i` is met twice along one terminal history.

## Main definitions

* `ExtensiveFormGame.trace`: the personal trace of a player along a terminal history.
* `ExtensiveFormGame.PerfectRecall`: equal own pasts at all occurrences of each information set.
* `ExtensiveFormGame.ownPrefix`: the own past leading to an information set.
* `ExtensiveFormGame.OccursAfter`: some decision occurrence of an information set has a given
  own past, read off the tree itself rather than from terminal histories.

## Main statements

* `ExtensiveFormGame.PerfectRecall.ownPrefix_eq`: under perfect recall, every occurrence of
  an information set is preceded by `ownPrefix`.
* `ExtensiveFormGame.PerfectRecall.nodup_trace`: under perfect recall, no information set of
  the player is met twice along a terminal history.
* `ExtensiveFormGame.occursAfter_iff_exists_trace`: with nonempty action types, every decision
  occurrence is represented in the trace of some terminal history, with the same own past.
* `ExtensiveFormGame.perfectRecall_iff_occursAfter`: perfect recall is equivalently the
  occurrence-level condition that each information set has a single own past.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994, §11.4 and
  Definition 203.3.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w}

/-- An own move of player `i`: an information set of `i` and the action taken there. -/
abbrev OwnMove (A : ∀ i, I i → Type w) (i : ι) := Σ h : I i, A i h

/-- The record that a decision of player `j` at `h` with action `a` leaves in the personal trace
of player `i`: the move itself if `j = i`, and nothing otherwise. -/
def ownMove [DecidableEq ι] (i j : ι) (h : I j) (a : A j h) : List (OwnMove A i) :=
  if hj : j = i then by subst hj; exact [⟨h, a⟩] else []

@[simp]
theorem ownMove_self [DecidableEq ι] (i : ι) (h : I i) (a : A i h) :
    ownMove i i h a = [⟨h, a⟩] := by
  simp [ownMove]

theorem ownMove_of_ne [DecidableEq ι] {i j : ι} (hj : j ≠ i) (h : I j) (a : A j h) :
    (ownMove i j h a : List (OwnMove A i)) = [] := by
  simp [ownMove, hj]

/-- The personal trace of player `i` along a terminal history: the information sets of `i` on the
path, in order from the root, each with the action chosen there. -/
def trace [DecidableEq ι] (i : ι) : (t : ExtensiveFormGame ι I A) → t.Leaf → List (OwnMove A i)
  | .terminal _, _ => []
  | .chance _ next, l => trace i (next l.1) l.2
  | .decision j h next, l => ownMove i j h l.1 ++ trace i (next l.1) l.2

@[simp]
theorem trace_chance [DecidableEq ι] (i : ι) {n : ℕ} (law : PMF (Fin n))
    (next : Fin n → ExtensiveFormGame ι I A) (a : Fin n) (l : (next a).Leaf) :
    (chance law next).trace i (⟨a, l⟩ : Σ a, (next a).Leaf) = (next a).trace i l :=
  rfl

@[simp]
theorem trace_decision [DecidableEq ι] (i j : ι) (h : I j)
    (next : A j h → ExtensiveFormGame ι I A) (a : A j h) (l : (next a).Leaf) :
    (decision j h next).trace i (⟨a, l⟩ : Σ a, (next a).Leaf) =
      ownMove i j h a ++ (next a).trace i l :=
  rfl

/-- Player `i` has perfect recall in `t` when all occurrences of each information set of `i`
have the same own past. An occurrence is a position in the personal trace of a terminal
history; its own past is the part of the trace before it. -/
def PerfectRecall [DecidableEq ι] (t : ExtensiveFormGame ι I A) (i : ι) : Prop :=
  ∀ (l l' : t.Leaf) (p q p' q' : List (OwnMove A i)) (h : I i) (a a' : A i h),
    t.trace i l = p ++ ⟨h, a⟩ :: q → t.trace i l' = p' ++ ⟨h, a'⟩ :: q' → p = p'

open Classical in
/-- The own past of player `i` leading to information set `h`: the trace prefix before some
occurrence of `h`, or `[]` if `h` never occurs. Under perfect recall it does not depend on the
occurrence. -/
noncomputable def ownPrefix [DecidableEq ι] (t : ExtensiveFormGame ι I A) (i : ι) (h : I i) :
    List (OwnMove A i) :=
  if hx : ∃ p, ∃ (l : t.Leaf) (q : List (OwnMove A i)) (a : A i h),
      t.trace i l = p ++ ⟨h, a⟩ :: q then hx.choose else []

variable [DecidableEq ι] {t : ExtensiveFormGame ι I A} {i : ι}

/-- Under perfect recall, every occurrence of `h` is preceded by `ownPrefix t i h`. -/
theorem PerfectRecall.ownPrefix_eq (hr : t.PerfectRecall i) {l : t.Leaf}
    {p q : List (OwnMove A i)} {h : I i} {a : A i h} (hl : t.trace i l = p ++ ⟨h, a⟩ :: q) :
    t.ownPrefix i h = p := by
  have hx : ∃ p, ∃ (l : t.Leaf) (q : List (OwnMove A i)) (a : A i h),
      t.trace i l = p ++ ⟨h, a⟩ :: q := ⟨p, l, q, a, hl⟩
  rw [ownPrefix, dite_eq_left hx]
  obtain ⟨l', q', a', hl'⟩ := hx.choose_spec
  exact hr l' l _ _ _ _ h a' a hl' hl

omit [DecidableEq ι] in
/-- A list of own moves in which no two positions carry the same information set has no
duplicate information sets. -/
theorem nodup_map_fst_of_forall_ne {T : List (OwnMove A i)}
    (hT : ∀ (p : List (OwnMove A i)) (x : OwnMove A i) (m : List (OwnMove A i))
      (y : OwnMove A i) (q : List (OwnMove A i)), T = p ++ x :: (m ++ y :: q) → x.1 ≠ y.1) :
    (T.map Sigma.fst).Nodup := by
  induction T with
  | nil => simp
  | cons x T ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih fun p x' m y q hs => hT (x :: p) x' m y q (by simp [hs])⟩
    intro hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx
    obtain ⟨m, q, rfl⟩ := List.append_of_mem hy
    exact hT [] x m y q (by simp) hxy.symm

/-- Under perfect recall, no information set of player `i` is met twice along a terminal
history. -/
theorem PerfectRecall.nodup_trace (hr : t.PerfectRecall i) (l : t.Leaf) :
    ((t.trace i l).map Sigma.fst).Nodup := by
  refine nodup_map_fst_of_forall_ne fun p x m y q hs hxy => ?_
  obtain ⟨h, a⟩ := x
  obtain ⟨h', b⟩ := y
  obtain rfl : h = h' := hxy
  have h₂ : t.trace i l = (p ++ ⟨h, a⟩ :: m) ++ ⟨h, b⟩ :: q := by simp [hs]
  have := congrArg List.length (hr l l p (m ++ ⟨h, b⟩ :: q) _ q h a b hs h₂)
  simp at this

/-- `OccursAfter i h t p`: some decision occurrence of player `i` at information set `h` in `t`
has own past `p`, the record of the moves of `i` on the path from the root to it. -/
inductive OccursAfter (i : ι) (h : I i) :
    ExtensiveFormGame ι I A → List (OwnMove A i) → Prop
  /-- The root is a decision of `i` at `h`, with empty own past. -/
  | here {next : A i h → ExtensiveFormGame ι I A} : OccursAfter i h (.decision i h next) []
  /-- An occurrence below a chance move keeps its own past. -/
  | chance {n : ℕ} {law : PMF (Fin n)} {next : Fin n → ExtensiveFormGame ι I A} (a : Fin n)
      {p : List (OwnMove A i)} :
      OccursAfter i h (next a) p → OccursAfter i h (.chance law next) p
  /-- An occurrence below a decision move records that move if it is a move of `i`. -/
  | decision {j : ι} {h' : I j} {next : A j h' → ExtensiveFormGame ι I A} (a : A j h')
      {p : List (OwnMove A i)} :
      OccursAfter i h (next a) p → OccursAfter i h (.decision j h' next) (ownMove i j h' a ++ p)

omit [DecidableEq ι] in
/-- With nonempty action types, every tree has a terminal history. Chance laws are probability
mass functions, so their outcome types are nonempty. -/
theorem nonempty_leaf [∀ i h, Nonempty (A i h)] :
    ∀ t : ExtensiveFormGame ι I A, Nonempty t.Leaf
  | .terminal _ => ⟨PUnit.unit⟩
  | .chance law next => by
    obtain ⟨a, -⟩ := law.support_nonempty
    obtain ⟨l⟩ := nonempty_leaf (next a)
    exact ⟨⟨a, l⟩⟩
  | .decision _ h next => by
    obtain ⟨a⟩ := (inferInstance : Nonempty (A _ h))
    obtain ⟨l⟩ := nonempty_leaf (next a)
    exact ⟨⟨a, l⟩⟩

/-- Every position of a terminal history's personal trace is a decision occurrence with the
trace prefix as own past. -/
theorem occursAfter_of_trace_eq : ∀ {t : ExtensiveFormGame ι I A} {l : t.Leaf}
    {p q : List (OwnMove A i)} {h : I i} {a : A i h},
    t.trace i l = p ++ ⟨h, a⟩ :: q → OccursAfter i h t p
  | .terminal _, _, p, q, h, a, hl => by simp [trace] at hl
  | .chance _ next, ⟨b, l⟩, p, q, h, a, hl => .chance b (occursAfter_of_trace_eq (l := l) hl)
  | .decision j h' next, ⟨b, l⟩, p, q, h, a, hl => by
    have ih : ∀ {p q : List (OwnMove A i)} {h : I i} {a : A i h},
        (next b).trace i l = p ++ ⟨h, a⟩ :: q → OccursAfter i h (next b) p :=
      fun hl => occursAfter_of_trace_eq hl
    by_cases hj : j = i
    · subst hj
      rw [trace_decision, ownMove_self, List.singleton_append] at hl
      cases p with
      | nil =>
        obtain ⟨rfl, -⟩ := Sigma.mk.inj (List.cons.inj hl).1
        exact .here
      | cons x p =>
        obtain ⟨hx, hl₂⟩ := List.cons.inj hl
        subst hx
        have := OccursAfter.decision (i := j) (h := h) (next := next) b (ih hl₂)
        rwa [ownMove_self, List.singleton_append] at this
    · rw [trace_decision, ownMove_of_ne hj, List.nil_append] at hl
      have := OccursAfter.decision (i := i) (h := h) (next := next) b (ih hl)
      rwa [ownMove_of_ne hj, List.nil_append] at this

/-- With nonempty action types, every decision occurrence lies on the path of a terminal
history, and appears in its personal trace after exactly its own past. -/
theorem exists_trace_eq_of_occursAfter [∀ i h, Nonempty (A i h)] {h : I i} :
    ∀ {t : ExtensiveFormGame ι I A} {p : List (OwnMove A i)}, OccursAfter i h t p →
      ∃ (l : t.Leaf) (q : List (OwnMove A i)) (a : A i h), t.trace i l = p ++ ⟨h, a⟩ :: q
  | _, _, .here (next := next) => by
    obtain ⟨a⟩ := (inferInstance : Nonempty (A i h))
    obtain ⟨l⟩ := nonempty_leaf (next a)
    exact ⟨(⟨a, l⟩ : Σ a, (next a).Leaf), (next a).trace i l, a, by
      rw [trace_decision, ownMove_self]; rfl⟩
  | _, _, .chance (next := next) b ho => by
    obtain ⟨l, q, a, hl⟩ := exists_trace_eq_of_occursAfter ho
    exact ⟨(⟨b, l⟩ : Σ b, (next b).Leaf), q, a, hl⟩
  | _, _, .decision (next := next) b ho => by
    obtain ⟨l, q, a, hl⟩ := exists_trace_eq_of_occursAfter ho
    exact ⟨(⟨b, l⟩ : Σ b, (next b).Leaf), q, a, by rw [trace_decision, hl, List.append_assoc]⟩

/-- Decision occurrences are exactly the positions of terminal personal traces. -/
theorem occursAfter_iff_exists_trace [∀ i h, Nonempty (A i h)] {h : I i}
    {p : List (OwnMove A i)} :
    OccursAfter i h t p ↔
      ∃ (l : t.Leaf) (q : List (OwnMove A i)) (a : A i h), t.trace i l = p ++ ⟨h, a⟩ :: q :=
  ⟨exists_trace_eq_of_occursAfter, fun ⟨_, _, _, hl⟩ => occursAfter_of_trace_eq hl⟩

/-- With nonempty action types, perfect recall says exactly that all decision occurrences of
each information set of `i` have the same own past. -/
theorem perfectRecall_iff_occursAfter [∀ i h, Nonempty (A i h)] :
    t.PerfectRecall i ↔
      ∀ (h : I i) (p p' : List (OwnMove A i)), OccursAfter i h t p → OccursAfter i h t p' →
        p = p' := by
  constructor
  · intro hr h p p' ho ho'
    obtain ⟨l, q, a, hl⟩ := exists_trace_eq_of_occursAfter ho
    obtain ⟨l', q', a', hl'⟩ := exists_trace_eq_of_occursAfter ho'
    exact hr l l' p q p' q' h a a' hl hl'
  · intro hr l l' p q p' q' h a a' hl hl'
    exact hr h p p' (occursAfter_of_trace_eq hl) (occursAfter_of_trace_eq hl')

end ExtensiveFormGame

end MathlibExt.GameTheory
