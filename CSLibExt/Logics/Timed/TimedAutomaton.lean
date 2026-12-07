/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Timed automata

A clock valuation assigns every clock a nonnegative real number, following Sections 3.1
and 3.3 of Alur and Dill. Clock constraints are Boolean combinations of single-clock
comparisons against integer constants (Definition 3.6); diagonal constraints comparing
two clocks are out of scope (a Section 5.5 extension).

The paper's constants are nonnegative rationals, which reduce to nonnegative integers by
rescaling time (Section 4.1); the rescaling changes timestamps, so it is a presentation
change, not an identity on timed words; here signed integer constants are read in
the reals, so a negative constant keeps its real meaning.

The time domain, clock constraints and valuations, and timed transition tables follow
Sections 3.1 and 3.3 (Definition 3.6) and Definition 3.7 of Alur and Dill, transition
tables being, as static data, the case `invariant = fun _ => .tt` here. The location
invariants and the delay/action semantics follow Alur 1999, Section 1.

## Main definitions

* `ClockValuation`: maps every clock to a nonnegative real number.
* `ClockConstraint` with `Sat` and `bound`: diagonal-free constraints and per-clock bounds.
* `TimedAutomaton`: locations, invariants, edges and a certified per-clock ceiling.
* `TimedAutomaton.Delay`: time-passing steps preserving the location invariant.
* `TimedAutomaton.Step`: discrete edge steps with guard checks and resets.
* `TimedAutomaton.toLTS`: the concrete labelled-transition-system semantics.
* `TimedAutomaton.toLTSAbstract`: the time-abstract LTS view.

## References

* R. Alur and D. L. Dill, A theory of timed automata, Theoretical Computer Science 126
  (1994) 183-235.
* R. Alur, Timed automata, CAV 1999, LNCS 1633, pp. 8-22.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Timed

/-- A clock valuation: every clock maps to a nonnegative real number. -/
def ClockValuation (X : Type*) : Type _ := { v : X → Real // ∀ x, 0 ≤ v x }

/-- The clock valuation mapping every clock to `0`. -/
def ClockValuation.zero (X : Type*) : ClockValuation X := ⟨fun _ => 0, fun _ => le_refl 0⟩

/-- Shift every clock forward by `d`. -/
def ClockValuation.shift {X : Type*} (v : ClockValuation X) (d : NNReal) : ClockValuation X :=
  ⟨fun x => v.1 x + (d : Real), fun x => add_nonneg (v.2 x) d.2⟩

theorem ClockValuation.shift_zero {X : Type*} (v : ClockValuation X) : v.shift 0 = v := by
  refine Subtype.ext (funext fun x => ?_)
  change v.1 x + ((0 : NNReal) : Real) = v.1 x
  simp

theorem ClockValuation.shift_add {X : Type*} (v : ClockValuation X) (d e : NNReal) :
    (v.shift d).shift e = v.shift (d + e) := by
  refine Subtype.ext (funext fun x => ?_)
  change v.1 x + (d : Real) + (e : Real) = v.1 x + ((d + e : NNReal) : Real)
  rw [NNReal.coe_add, add_assoc]

theorem ClockValuation.shift_apply {X : Type*} (v : ClockValuation X) (d : NNReal) (x : X) :
    (v.shift d).1 x = v.1 x + (d : Real) := rfl

open scoped Classical in
/-- Reset the clocks in `r` to `0`, leaving the others unchanged. -/
noncomputable def ClockValuation.reset {X : Type*} (v : ClockValuation X) (r : Set X) :
    ClockValuation X :=
  ⟨fun x => if x ∈ r then 0 else v.1 x, fun x => by
    by_cases h : x ∈ r
    · simp [h]
    · simp [h, v.2 x]⟩

open scoped Classical in
theorem ClockValuation.reset_apply_mem {X : Type*} (v : ClockValuation X) (r : Set X) (x : X) :
    x ∈ r → (v.reset r).1 x = 0 := by
  intro h
  change (if x ∈ r then (0 : Real) else v.1 x) = 0
  simp [h]

open scoped Classical in
theorem ClockValuation.reset_apply_notMem {X : Type*} (v : ClockValuation X) (r : Set X) (x : X) :
    x ∉ r → (v.reset r).1 x = v.1 x := by
  intro h
  change (if x ∈ r then (0 : Real) else v.1 x) = v.1 x
  simp [h]

theorem ClockValuation.reset_empty {X : Type*} (v : ClockValuation X) :
    v.reset (∅ : Set X) = v :=
  Subtype.ext (funext fun x => reset_apply_notMem v ∅ x (Set.notMem_empty x))

@[ext] theorem ClockValuation.ext {X : Type*} {v w : ClockValuation X}
    (h : ∀ x, v.1 x = w.1 x) : v = w :=
  Subtype.ext (funext h)

/-- Diagonal-free clock constraints: Boolean combinations of single-clock comparisons
against integer constants. -/
inductive ClockConstraint (X : Type*) : Type _
  | tt : ClockConstraint X
  | ff : ClockConstraint X
  | le (x : X) (c : Int) : ClockConstraint X
  | lt (x : X) (c : Int) : ClockConstraint X
  | and (g h : ClockConstraint X) : ClockConstraint X
  | or (g h : ClockConstraint X) : ClockConstraint X
  | not (g : ClockConstraint X) : ClockConstraint X

/-- Satisfaction of a clock constraint by a clock valuation. -/
def ClockConstraint.Sat {X : Type*} (v : ClockValuation X) : ClockConstraint X → Prop
  | .tt => True
  | .ff => False
  | .le x c => v.1 x ≤ (c : Real)
  | .lt x c => v.1 x < (c : Real)
  | .and g h => ClockConstraint.Sat v g ∧ ClockConstraint.Sat v h
  | .or g h => ClockConstraint.Sat v g ∨ ClockConstraint.Sat v h
  | .not g => ¬ClockConstraint.Sat v g

namespace ClockConstraint

/-- `x ≥ c`, as the negation of `x < c`. -/
def ge {X : Type*} (x : X) (c : Int) : ClockConstraint X := .not (.lt x c)

/-- `x > c`, as the negation of `x ≤ c`. -/
def gt {X : Type*} (x : X) (c : Int) : ClockConstraint X := .not (.le x c)

/-- `x = c`, as the conjunction of `x ≤ c` and `x ≥ c`. -/
def eq {X : Type*} (x : X) (c : Int) : ClockConstraint X := .and (.le x c) (.ge x c)

@[simp]
theorem sat_ge {X : Type*} (v : ClockValuation X) (x : X) (c : Int) :
    (ge x c).Sat v ↔ (c : Real) ≤ v.1 x := not_lt

@[simp]
theorem sat_gt {X : Type*} (v : ClockValuation X) (x : X) (c : Int) :
    (gt x c).Sat v ↔ (c : Real) < v.1 x := not_le

@[simp]
theorem sat_eq {X : Type*} (v : ClockValuation X) (x : X) (c : Int) :
    (eq x c).Sat v ↔ v.1 x = (c : Real) := by
  simp only [eq, Sat, sat_ge]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨le_of_eq h, le_of_eq h.symm⟩⟩

/-- Per-clock effective bound: the largest `Int.toNat` of a constant compared
against the clock; 0 if there is none. -/
def bound {X : Type*} [DecidableEq X] : ClockConstraint X → X → Nat
  | .tt, _ => 0
  | .ff, _ => 0
  | .le x c, y => if y = x then Int.toNat c else 0
  | .lt x c, y => if y = x then Int.toNat c else 0
  | .and g h, y => max (g.bound y) (h.bound y)
  | .or g h, y => max (g.bound y) (h.bound y)
  | .not g, y => g.bound y

end ClockConstraint

/-- A timed automaton with finite locations, actions and clocks. Edges are given as a
relation over source, action, guard, reset set and target. `ceil` is a certified
per-clock ceiling covering every effective constant in every guard and invariant; it
is not claimed to be the least such maximum. Guards and invariants are diagonal-free
`ClockConstraint`s. The edge relation need not be finite: only the location, action
and clock types are. -/
structure TimedAutomaton (Loc Act Clock : Type*) [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] where
  /-- Initial locations (may be empty). -/
  initial : Set Loc
  /-- Location invariants; `tt` means no constraint. -/
  invariant : Loc → ClockConstraint Clock
  /-- Edges: source, action, guard, reset set, target. -/
  Trans : Loc → Act → ClockConstraint Clock → Set Clock → Loc → Prop
  /-- Certified per-clock ceiling (cmax). -/
  ceil : Clock → Nat
  /-- The ceiling covers every guard constant. -/
  ceil_guard : ∀ {q : Loc} {a : Act} {g : ClockConstraint Clock} {r : Set Clock}
    {q' : Loc}, Trans q a g r q' → ∀ x, g.bound x ≤ ceil x
  /-- The ceiling covers every invariant constant. -/
  ceil_invariant : ∀ (q : Loc) (x : Clock), (invariant q).bound x ≤ ceil x

namespace TimedAutomaton

/-- A configuration: a location with a clock valuation. -/
abbrev Config (Loc Clock : Type*) : Type _ := Loc × ClockValuation Clock

/-- A configuration is valid when its location invariant holds. -/
def Valid {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    (c : Config Loc Clock) : Prop :=
  (A.invariant c.1).Sat c.2

/-- Initial configurations: initial location, all clocks zero, valid. -/
def IsInitial {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    (c : Config Loc Clock) : Prop :=
  c.1 ∈ A.initial ∧ c.2 = ClockValuation.zero Clock ∧ Valid A c

/-- Delay step of duration d: same location, all clocks advance by d, and the
invariant holds after every `t` with `0 ≤ t ≤ d`, endpoints included. -/
def Delay {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock) (d : NNReal)
    (c c' : Config Loc Clock) : Prop :=
  c'.1 = c.1 ∧ c'.2 = c.2.shift d ∧
    ∀ t : NNReal, t ≤ d → (A.invariant c.1).Sat (c.2.shift t)

/-- Discrete step along an edge with action a: the source is valid, the guard
holds now, resets are simultaneous, and the target invariant holds. -/
def Step {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock) (a : Act)
    (c c' : Config Loc Clock) : Prop :=
  ∃ g r, A.Trans c.1 a g r c'.1 ∧ Valid A c ∧ g.Sat c.2 ∧
    c'.2 = c.2.reset r ∧ Valid A c'

theorem delay_zero_of_valid {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {c : Config Loc Clock} (h : Valid A c) : Delay A 0 c c := by
  refine ⟨rfl, (ClockValuation.shift_zero _).symm, fun t ht => ?_⟩
  have ht0 : t = 0 := le_antisymm ht zero_le
  rw [ht0, ClockValuation.shift_zero]
  exact h

theorem not_delay_of_not_valid {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {d : NNReal} {c c' : Config Loc Clock} (h : ¬Valid A c) :
    ¬Delay A d c c' := by
  intro hd
  obtain ⟨-, -, hmid⟩ := hd
  have h0 := hmid 0 zero_le
  rw [ClockValuation.shift_zero] at h0
  exact h h0

theorem delay_valid_target {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {d : NNReal} {c c' : Config Loc Clock} (h : Delay A d c c') :
    Valid A c' := by
  obtain ⟨h1, h2, hmid⟩ := h
  have hd := hmid d le_rfl
  change (A.invariant c'.1).Sat c'.2
  rw [h1, h2]
  exact hd

theorem delay_add {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {d e : NNReal} {c c' c'' : Config Loc Clock} (h1 : Delay A d c c')
    (h2 : Delay A e c' c'') : Delay A (d + e) c c'' := by
  obtain ⟨h1loc, h1val, h1mid⟩ := h1
  obtain ⟨h2loc, h2val, h2mid⟩ := h2
  refine ⟨h2loc.trans h1loc, ?_, ?_⟩
  · rw [h2val, h1val]
    exact ClockValuation.shift_add _ _ _
  · intro t ht
    by_cases hle : t ≤ d
    · exact h1mid t hle
    · have hlt : d < t := lt_of_not_ge hle
      have hsub : t - d ≤ e := by
        rw [tsub_le_iff_right]
        rwa [add_comm e d]
      have h2s := h2mid (t - d) hsub
      rw [h1loc, h1val, ClockValuation.shift_add,
        add_tsub_cancel_of_le hlt.le] at h2s
      exact h2s

theorem step_valid_source {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {a : Act} {c c' : Config Loc Clock} (h : Step A a c c') : Valid A c := by
  obtain ⟨-, -, -, hvalid, -, -, -⟩ := h
  exact hvalid

theorem step_valid_target {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {a : Act} {c c' : Config Loc Clock} (h : Step A a c c') : Valid A c' := by
  obtain ⟨-, -, -, -, -, -, hvalid⟩ := h
  exact hvalid

/-- Labels of the concrete semantics: a delay duration or a discrete action. -/
abbrev Label (Act : Type*) : Type _ := NNReal ⊕ Act

/-- The concrete semantics as a labelled transition system: delay durations and discrete
actions as disjoint labels. -/
def toLTS {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock) :
    LTS (Config Loc Clock) (Label Act) where
  Tr c l c' := match l with
    | .inl d => Delay A d c c'
    | .inr a => Step A a c c'

/-- The time-abstract view: forget the delay duration, keep the action labels. Delay
steps stay separate under one anonymous delay label with no duration, unlike the
time-abstract transition system `U_A` of Alur 1999 Section 2, where an action step
absorbs the delay before it; this is the delay/action semantics of Section 1 with
durations erased. -/
def toLTSAbstract {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock) :
    LTS (Config Loc Clock) (Unit ⊕ Act) where
  Tr c l c' := match l with
    | .inl _ => ∃ d, Delay A d c c'
    | .inr a => Step A a c c'

theorem toLTS_tr_inl {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {c : Config Loc Clock} {d : NNReal} {c' : Config Loc Clock} :
    (toLTS A).Tr c (.inl d) c' ↔ Delay A d c c' := Iff.rfl

theorem toLTS_tr_inr {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {c : Config Loc Clock} {a : Act} {c' : Config Loc Clock} :
    (toLTS A).Tr c (.inr a) c' ↔ Step A a c c' := Iff.rfl

theorem toLTSAbstract_tr_inl {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {c : Config Loc Clock} {c' : Config Loc Clock} :
    (toLTSAbstract A).Tr c (.inl ()) c' ↔ ∃ d, Delay A d c c' := Iff.rfl

theorem toLTSAbstract_tr_inr {Loc Act Clock : Type*} [Finite Loc] [Finite Act]
    [Finite Clock] [DecidableEq Clock] (A : TimedAutomaton Loc Act Clock)
    {c : Config Loc Clock} {a : Act} {c' : Config Loc Clock} :
    (toLTSAbstract A).Tr c (.inr a) c' ↔ Step A a c c' := Iff.rfl

end TimedAutomaton

end Cslib.Timed
