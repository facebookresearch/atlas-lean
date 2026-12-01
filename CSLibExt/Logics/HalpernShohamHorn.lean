/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Basic

/-!
# Horn fragments of Halpern–Shoham logic

Worlds are nonempty closed intervals of a linear order, including punctual intervals. This
choice of worlds is separate from whether an Allen relation uses strict or weak comparisons.
A Horn clause is global: its conclusion is required at every interval at which all its
premises hold, not just at intervals accessible from the evaluation point.

See [Bresolin et al., §§1–2](https://arxiv.org/abs/1604.03515v5). We use the twelve endpoint
conditions displayed in §2, in particular the target-length condition in both `after` and
`afterBar`. We do not formalize decision procedures or complexity bounds.
-/

@[expose] public section

namespace Cslib.Logic.HalpernShohamHorn

universe u v

/-- The six Allen relations of HS and their six barred counterparts. -/
inductive Relation where
  /-- The target starts at the end of the source. -/
  | after
  /-- The target shares the start of the source and ends earlier. -/
  | begins
  /-- The target starts later and shares the end of the source. -/
  | ends
  /-- The target is strictly inside the source. -/
  | during
  /-- The target starts after the end of the source. -/
  | later
  /-- The target starts inside the source and ends after it. -/
  | overlaps
  /-- The target ends at the start of the source and has the required length. -/
  | afterBar
  /-- The converse of `begins`. -/
  | beginsBar
  /-- The converse of `ends`. -/
  | endsBar
  /-- The converse of `during`. -/
  | duringBar
  /-- The converse of `later`. -/
  | laterBar
  /-- The converse of `overlaps`. -/
  | overlapsBar
  deriving DecidableEq

/-- Each strict endpoint comparison can be kept strict or replaced by a weak comparison. -/
inductive Comparison where
  /-- Use `<`. -/
  | strict
  /-- Use `≤`. -/
  | weak
  deriving DecidableEq

/-- The comparisons of an Allen relation are all strict or all weak; different relations may
use different choices. The uniform choices give the irreflexive and reflexive semantics. -/
abbrev Semantics := Relation → Comparison

variable {T : Type u} {Atom : Type v} [LinearOrder T]

/-- Compare endpoints with the specified strictness. -/
def Comparison.rel : Comparison → T → T → Prop
  | .strict => (· < ·)
  | .weak => (· ≤ ·)

/-- The twelve endpoint tests of HS, replacing `<` by `≤` in the weak mode and leaving endpoint
identities unchanged. Both `after` and `afterBar` compare the two endpoints of the target.
In particular the strict forms are not exact converses on punctual intervals. -/
def Relation.Holds (r : Relation) (mode : Comparison) (i j : NonemptyInterval T) : Prop :=
  let c := mode.rel
  match r with
  | .after => i.snd = j.fst ∧ c j.fst j.snd
  | .begins => i.fst = j.fst ∧ c j.snd i.snd
  | .ends => c i.fst j.fst ∧ i.snd = j.snd
  | .during => c i.fst j.fst ∧ c j.snd i.snd
  | .later => c i.snd j.fst
  | .overlaps => c i.fst j.fst ∧ c j.fst i.snd ∧ c i.snd j.snd
  | .afterBar => j.snd = i.fst ∧ c j.fst j.snd
  | .beginsBar => i.fst = j.fst ∧ c i.snd j.snd
  | .endsBar => c j.fst i.fst ∧ i.snd = j.snd
  | .duringBar => c j.fst i.fst ∧ c i.snd j.snd
  | .laterBar => c j.snd i.fst
  | .overlapsBar => c j.fst i.fst ∧ c i.fst j.snd ∧ c j.snd i.snd

/-- The strict endpoint tests never relate an interval to itself. -/
theorem Relation.not_holds_strict_self (r : Relation) (i : NonemptyInterval T) :
    ¬r.Holds .strict i i := by
  have h : ¬(i.snd = i.fst ∧ i.fst < i.snd) := fun ⟨he, hl⟩ => (ne_of_lt hl) he.symm
  cases r <;> simp [Holds, Comparison.rel, h, not_lt_of_ge i.fst_le_snd]

/-- Every relation in the weak mode relates a punctual interval to itself. -/
theorem Relation.holds_weak_punctual_self (r : Relation) (a : T) :
    r.Holds .weak ⟨(a, a), le_rfl⟩ ⟨(a, a), le_rfl⟩ := by
  cases r <;> simp [Holds, Comparison.rel]

/-- Replacing the strict comparisons by weak ones adds edges and removes none. -/
theorem Relation.holds_weak_of_strict (r : Relation) {i j : NonemptyInterval T}
    (h : r.Holds .strict i j) : r.Holds .weak i j := by
  cases r <;> simp only [Holds, Comparison.rel] at h ⊢
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨h.1.le, h.2⟩
  · exact ⟨h.1.le, h.2.le⟩
  · exact h.le
  · exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨h.1.le, h.2⟩
  · exact ⟨h.1.le, h.2.le⟩
  · exact h.le
  · exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- A valuation specifies the intervals on which each propositional variable holds. -/
abbrev Valuation (T : Type u) [LinearOrder T] (Atom : Type v) := Atom → Set (NonemptyInterval T)

/-- Literals are constants and atoms prefixed by any finite string of boxes and diamonds. -/
inductive Literal (Atom : Type v) where
  | top
  | bottom
  | atom (p : Atom)
  | diamond (r : Relation) (l : Literal Atom)
  | box (r : Relation) (l : Literal Atom)

/-- A Horn formula is a literal, a global Horn clause, or a conjunction of Horn formulas. -/
inductive Formula (Atom : Type v) where
  | literal (l : Literal Atom)
  /-- At every interval, if all premises hold, then the conclusion holds. -/
  | clause (premises : List (Literal Atom)) (conclusion : Literal Atom)
  | and (φ ψ : Formula Atom)

/-- A literal holds according to its atom valuation and the modal quantifiers over the
successors determined by its relation labels. -/
def Literal.SatisfiesAt (semantics : Semantics) (val : Valuation T Atom) :
    Literal Atom → NonemptyInterval T → Prop
  | .top, _ => True
  | .bottom, _ => False
  | .atom p, i => i ∈ val p
  | .diamond r l, i => ∃ j, r.Holds (semantics r) i j ∧ l.SatisfiesAt semantics val j
  | .box r l, i => ∀ j, r.Holds (semantics r) i j → l.SatisfiesAt semantics val j

/-- Satisfaction checks literals at the given interval, evaluates clauses at all intervals,
and requires both conjuncts of a conjunction to hold. -/
def Formula.SatisfiesAt (semantics : Semantics) (val : Valuation T Atom) :
    Formula Atom → NonemptyInterval T → Prop
  | .literal l, i => l.SatisfiesAt semantics val i
  | .clause ls l, _ => ∀ j, (∀ p ∈ ls, p.SatisfiesAt semantics val j) →
      l.SatisfiesAt semantics val j
  | .and φ ψ, i => φ.SatisfiesAt semantics val i ∧ ψ.SatisfiesAt semantics val i

/-- Enlarging the atom valuation preserves the truth of every literal. -/
theorem Literal.satisfiesAt_mono (l : Literal Atom) (semantics : Semantics)
    {val val' : Valuation T Atom} (h : ∀ p, val p ⊆ val' p) {i : NonemptyInterval T}
    (hl : l.SatisfiesAt semantics val i) : l.SatisfiesAt semantics val' i := by
  induction l generalizing i with
  | top => exact hl
  | bottom => exact hl
  | atom p => exact h p hl
  | diamond r l ih =>
    obtain ⟨j, hr, hj⟩ := hl
    exact ⟨j, hr, ih hj⟩
  | box r l ih =>
    exact fun j hj => ih (hl j hj)

/-- A clause's truth does not depend on the interval at which the formula is evaluated. -/
theorem Formula.clause_satisfiesAt_iff (semantics : Semantics) (val : Valuation T Atom)
    (ls : List (Literal Atom)) (l : Literal Atom) (i j : NonemptyInterval T) :
    (Formula.clause ls l).SatisfiesAt semantics val i ↔
      (Formula.clause ls l).SatisfiesAt semantics val j := Iff.rfl

/-- Choices of which modal operators are allowed in a Horn fragment. -/
inductive Fragment where
  | both
  | diamonds
  | boxes
  deriving DecidableEq

/-- A literal is in a fragment if all of its modal operators are permitted there. -/
def Literal.InFragment (fragment : Fragment) : Literal Atom → Prop
  | .top | .bottom | .atom _ => True
  | .diamond _ l => fragment ≠ .boxes ∧ l.InFragment fragment
  | .box _ l => fragment ≠ .diamonds ∧ l.InFragment fragment

/-- A formula is in a fragment if every literal in it is, including all premises and
conclusions of its global clauses. -/
def Formula.InFragment (fragment : Fragment) : Formula Atom → Prop
  | .literal l => l.InFragment fragment
  | .clause ls l => (∀ p ∈ ls, p.InFragment fragment) ∧ l.InFragment fragment
  | .and φ ψ => φ.InFragment fragment ∧ ψ.InFragment fragment

/-- A core formula may use only one-premise clauses and two-premise clauses concluding falsity.
Literals and conjunctions remain permitted, independently of the choice of modal operators. -/
def Formula.IsCore : Formula Atom → Prop
  | .literal _ => True
  | .clause [_] _ => True
  | .clause [_, _] .bottom => True
  | .clause _ _ => False
  | .and φ ψ => φ.IsCore ∧ ψ.IsCore

/-- A linear order is discrete here when all nonmaximal elements have an immediate successor
and all nonminimal elements have an immediate predecessor. -/
def IsDiscrete (T : Type u) [LinearOrder T] : Prop :=
  (∀ x : T, ¬IsMax x → ∃ y, x ⋖ y) ∧ (∀ x : T, ¬IsMin x → ∃ y, y ⋖ x)

/-- Satisfiability in a class of linear orders means truth at some interval for some valuation
on a member of the class, with the specified comparison mode for each relation. -/
def Formula.Satisfiable (orders : (T : Type u) → LinearOrder T → Prop)
    (semantics : Semantics) (φ : Formula Atom) : Prop :=
  ∃ (T : Type u) (order : LinearOrder T), orders T order ∧
    ∃ (val : @Valuation T order Atom) (i : @NonemptyInterval T order.toLE),
      @Formula.SatisfiesAt T Atom order semantics val φ i

/-- Keep just one Allen relation in the usual single-relation Kripke model of the intervals. -/
def Valuation.toKripke (val : Valuation T Atom) (semantics : Semantics) (r : Relation)
    [Nonempty T] : Cslib.Modal.KripkeModel (NonemptyInterval T) Atom where
  nonempty_world := by obtain ⟨a⟩ := ‹Nonempty T›; exact ⟨⟨(a, a), le_rfl⟩⟩
  rel := r.Holds (semantics r)
  valuation i p := i ∈ val p

/-- All modal labels of the literal, if any, are equal to `r`. -/
def Literal.UsesOnly (r : Relation) : Literal Atom → Prop
  | .top | .bottom | .atom _ => True
  | .diamond s l | .box s l => s = r ∧ l.UsesOnly r

/-- Forget the labels on modal operators. This preserves truth in the single-relation model
when all those labels are the selected relation. -/
def Literal.toModal : Literal Atom → Cslib.Modal.Formula Atom
  | .top => .top
  | .bottom => .bot
  | .atom p => .atom p
  | .diamond _ l => l.toModal.dia
  | .box _ l => .box l.toModal

/-- A literal using only one Allen relation has exactly the semantics of its ordinary modal
translation on the Kripke model for that relation. -/
theorem Literal.satisfiesAt_toModal (l : Literal Atom) (semantics : Semantics)
    (val : Valuation T Atom) [Nonempty T] {r : Relation} (h : l.UsesOnly r)
    (i : NonemptyInterval T) :
    (val.toKripke semantics r).Satisfies i l.toModal ↔ l.SatisfiesAt semantics val i := by
  induction l generalizing i with
  | top => simp [toModal, SatisfiesAt]
  | bottom => rfl
  | atom => rfl
  | diamond s l ih =>
    obtain ⟨rfl, hl⟩ := h
    simp only [toModal, Cslib.Modal.KripkeModel.satisfies_dia, SatisfiesAt, ih hl]
    rfl
  | box s l ih =>
    obtain ⟨rfl, hl⟩ := h
    simp only [toModal, Cslib.Modal.KripkeModel.satisfies_box, SatisfiesAt, ih hl]
    rfl

end Cslib.Logic.HalpernShohamHorn
