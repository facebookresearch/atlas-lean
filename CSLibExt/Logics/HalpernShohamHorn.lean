/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Basic

/-!
# Horn fragments of Halpern–Shoham logic

Worlds are nonempty closed intervals of a linear order, including punctual intervals. This
choice of worlds is separate from whether an Allen relation uses strict or weak comparisons.
A Horn clause is global: its conclusion is required at every interval at which all its
premises hold, not just at intervals accessible from the evaluation point.

The logic is due to Halpern and Shoham, *A propositional modal logic of time intervals* (1991),
based on Allen's interval relations (*Maintaining knowledge about temporal intervals*, 1983).
For the Horn fragments and the precise endpoint tests below, see
[Bresolin et al., §§1–2](https://arxiv.org/abs/1604.03515v5). Their tests compare the target
endpoints in both `after` and `afterBar`. No decision procedure or complexity bound is proved.
-/

@[expose] public section

namespace Cslib.Logic.HalpernShohamHorn

universe u v

/-- The six Allen relations of HS and their six barred counterparts. Inequalities in the
endpoint tests use the chosen comparison mode. -/
inductive Relation where
  /-- The source end equals the target start, and the target endpoints pass the length test. -/
  | after
  /-- The starts agree, and the target end is compared with the source end. -/
  | begins
  /-- The ends agree, and the source start is compared with the target start. -/
  | ends
  /-- Compare source start to target start and target end to source end. -/
  | during
  /-- Compare source end to target start. -/
  | later
  /-- Compare the chain source start, target start, source end, target end. -/
  | overlaps
  /-- The target end equals the source start, and the target endpoints pass the length test. -/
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

/-- For source `[x, y]`, target `[x', y']`, and `≺` equal to `<` in strict mode or `≤` in
weak mode, the endpoint conditions of Bresolin et al. (§2) are:

* `after`: `y = x'` and `x' ≺ y'`.
* `begins`: `x = x'` and `y' ≺ y`.
* `ends`: `x ≺ x'` and `y = y'`.
* `during`: `x ≺ x'` and `y' ≺ y`.
* `later`: `y ≺ x'`.
* `overlaps`: `x ≺ x' ≺ y ≺ y'`.
* `afterBar`: `y' = x` and `x' ≺ y'`.
* `beginsBar`: `x = x'` and `y ≺ y'`.
* `endsBar`: `x' ≺ x` and `y = y'`.
* `duringBar`: `x' ≺ x` and `y ≺ y'`.
* `laterBar`: `y' ≺ x`.
* `overlapsBar`: `x' ≺ x ≺ y' ≺ y`.

The target length is tested in both `after` and `afterBar`, so their strict forms need
not be converses when punctual intervals are allowed. -/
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

/-- Truth and falsity are constant, and an atom is true at exactly the intervals in its
valuation set. A diamond holds when some successor for its relation label satisfies the
operand. A box requires the operand at every such successor, and is true when there are none.
Each label uses its assigned strict or weak endpoint tests. -/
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

end Cslib.Logic.HalpernShohamHorn
