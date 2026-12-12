/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.SLDResolution

/-!
# Ordered resolution with selection

First-order literals and clauses (finite multisets of literals) over the atoms of
`Cslib.LogicProgramming.SLD`, admissible atom orderings with their extensions to literals and to
clauses, selection functions, and the calculus `Res^≻_sel` of ordered resolution and ordered
factorization with selection, with its conclusion operator and saturated clause sets.

## Main definitions

* `Cslib.AutomatedReasoning.OrderedResolution.AtomOrdering`
* `Cslib.AutomatedReasoning.OrderedResolution.SelectionFunction`
* `Cslib.AutomatedReasoning.OrderedResolution.resSel`

## References

* U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics, winter
  semester 2019/20, Section 3.10 (clause orderings, p. 66) and Section 3.13 (pp. 81–84),
  https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.OrderedResolution

universe u v

open Cslib.LogicProgramming.SLD (Atom Substitution encodeAtom encodeTerm)

variable {L : FirstOrder.Language.{u, v}}

/-- **Ground atoms.** An atom is ground when none of its arguments contains a variable. -/
def IsGroundAtom (A : Atom L) : Prop := A.vars = ∅

/-- **Literals.** A literal is an atom `A` or its negation `¬A`. -/
inductive Literal (L : FirstOrder.Language.{u, v}) where
  /-- The positive literal `A`. -/
  | pos (A : Atom L)
  /-- The negative literal `¬A`. -/
  | neg (A : Atom L)

namespace Literal

/-- **The atom of a literal.** The atom `A` of the literal `A` or `¬A`. -/
def atom : Literal L → Atom L
  | pos A => A
  | neg A => A

/-- **Negative literals.** A literal is negative when it has the form `¬A`. -/
def IsNegative : Literal L → Prop
  | pos _ => False
  | neg _ => True

/-- **Substitution into a literal.** Applying a substitution to a literal applies it to its
atom. -/
def subst (l : Literal L) (σ : Substitution L) : Literal L :=
  match l with
  | pos A => pos (A.subst σ)
  | neg A => neg (A.subst σ)

/-- **Renaming a literal.** Renaming the variables of a literal renames those of its atom. -/
def relabel (l : Literal L) (ρ : Equiv.Perm ℕ) : Literal L :=
  match l with
  | pos A => pos (A.relabel ρ)
  | neg A => neg (A.relabel ρ)

end Literal

/-- **Clauses.** A clause is a finite multiset of literals, read as their disjunction with its
variables universally quantified; the empty multiset is the empty clause. -/
abbrev Clause (L : FirstOrder.Language.{u, v}) := Multiset (Literal L)

namespace Clause

/-- **Substitution into a clause.** Applying a substitution to a clause applies it to each
literal occurrence. -/
def subst (C : Clause L) (σ : Substitution L) : Clause L := C.map fun l ↦ l.subst σ

/-- **Renaming a clause.** Renaming the variables of a clause renames them in each literal
occurrence. -/
def relabel (C : Clause L) (ρ : Equiv.Perm ℕ) : Clause L := C.map fun l ↦ l.relabel ρ

/-- **Variables of a clause.** The variables occurring in the atoms of a clause's literals. -/
def vars (C : Clause L) : Set ℕ := {x | ∃ l ∈ C, x ∈ l.atom.vars}

end Clause

/-- **Most general unifiers of two atoms.** `σ` is a most general unifier of the atoms `A` and
`B`, through the term encoding of atoms used for unification. -/
def IsMGUOfAtoms (σ : Substitution L) (A B : Atom L) : Prop :=
  Unification.IsMGU (fun x ↦ encodeTerm (σ x)) [(encodeAtom A, encodeAtom B)]

/-- **Admissible atom orderings.** A strict ordering `≻` on atoms that is well-founded, total on
ground atoms and stable under substitutions: `A ≻ B` implies `Aσ ≻ Bσ`. -/
structure AtomOrdering (L : FirstOrder.Language.{u, v}) where
  /-- The ordering `A ≻ B`. -/
  gt : Atom L → Atom L → Prop
  /-- `≻` is transitive. -/
  trans : ∀ A B C, gt A B → gt B C → gt A C
  /-- `≻` is well-founded: there is no infinite descending chain `A₀ ≻ A₁ ≻ ⋯`. -/
  wf : WellFounded fun A B ↦ gt B A
  /-- Distinct ground atoms are comparable. -/
  total_ground : ∀ A B, IsGroundAtom A → IsGroundAtom B → A ≠ B → gt A B ∨ gt B A
  /-- `≻` is stable under substitutions. -/
  stable : ∀ A B (σ : Substitution L), gt A B → gt (A.subst σ) (B.subst σ)

namespace AtomOrdering

variable (ord : AtomOrdering L)

/-- **The literal ordering.** `[¬]A ≻ [¬]B` whenever `A ≻ B`, and `¬A ≻ A`. -/
inductive LitGt : Literal L → Literal L → Prop
  /-- `A ≻ B` gives `A ≻ B` on positive literals. -/
  | pos_pos {A B : Atom L} : ord.gt A B → LitGt (.pos A) (.pos B)
  /-- `A ≻ B` gives `A ≻ ¬B`. -/
  | pos_neg {A B : Atom L} : ord.gt A B → LitGt (.pos A) (.neg B)
  /-- `A ≻ B` gives `¬A ≻ B`. -/
  | neg_pos {A B : Atom L} : ord.gt A B → LitGt (.neg A) (.pos B)
  /-- `A ≻ B` gives `¬A ≻ ¬B`. -/
  | neg_neg {A B : Atom L} : ord.gt A B → LitGt (.neg A) (.neg B)
  /-- `¬A ≻ A`. -/
  | neg_self (A : Atom L) : LitGt (.neg A) (.pos A)

/-- **The reflexive literal ordering.** `l ⪰ m` when `l = m` or `l ≻ m`. -/
def LitGe (l m : Literal L) : Prop := l = m ∨ ord.LitGt l m

/-- **The clause ordering.** The multiset extension of the literal ordering: `M ≻ N` when
`M = Z + X` and `N = Z + Y` with `X` nonempty and every literal of `Y` below some literal of
`X`. -/
def ClauseGt (M N : Clause L) : Prop :=
  ∃ X Y Z : Clause L, X ≠ 0 ∧ M = Z + X ∧ N = Z + Y ∧ ∀ y ∈ Y, ∃ x ∈ X, ord.LitGt x y

/-- **The reflexive clause ordering.** `M ⪰ N` when `M = N` or `M ≻ N`. -/
def ClauseGe (M N : Clause L) : Prop := M = N ∨ ord.ClauseGt M N

end AtomOrdering

/-- **Selection functions.** A selection function maps each clause to a sub-multiset of its
negative literal occurrences, the selected occurrences. -/
structure SelectionFunction (L : FirstOrder.Language.{u, v}) where
  /-- The selected occurrences of a clause. -/
  sel : Clause L → Clause L
  /-- Only occurrences of the clause are selected. -/
  sel_le : ∀ C, sel C ≤ C
  /-- Only negative literals are selected. -/
  sel_negative : ∀ C, ∀ l ∈ sel C, l.IsNegative

/-- **Ordered resolvents.** From `D ∨ B` and `C ∨ ¬A`, the second renamed apart
by `ρ`, derive `(D ∨ Cρ)σ`, where `σ` is a most general unifier of `Aρ` and `B`, `Bσ ⋠ Lσ` for
every literal `L` of `D`, nothing is selected in `D ∨ B`, and either `¬A` is selected in
`C ∨ ¬A`, or nothing is selected there and `¬Aρσ ⊀ Lρσ` for every literal `L` of `C`. Selection
is read on the premises themselves; the renaming only separates their variables. -/
def IsOrderedResolvent (ord : AtomOrdering L) (sel : SelectionFunction L)
    (P₁ P₂ R : Clause L) : Prop :=
  ∃ (D C : Clause L) (B A : Atom L) (ρ : Equiv.Perm ℕ) (σ : Substitution L),
    P₁ = .pos B ::ₘ D ∧ P₂ = .neg A ::ₘ C ∧
    Disjoint (Clause.vars P₁) (Clause.vars (Clause.relabel P₂ ρ)) ∧
    IsMGUOfAtoms σ (A.relabel ρ) B ∧
    (∀ l ∈ D, ¬ ord.LitGe (l.subst σ) (Literal.pos (B.subst σ))) ∧
    sel.sel P₁ = 0 ∧
    (Literal.neg A ∈ sel.sel P₂ ∨
      (sel.sel P₂ = 0 ∧
        ∀ l ∈ C, ¬ ord.LitGt ((l.relabel ρ).subst σ) (Literal.neg ((A.relabel ρ).subst σ)))) ∧
    R = Clause.subst (D + Clause.relabel C ρ) σ

/-- **Ordered factors.** From `C ∨ A ∨ B` derive `(C ∨ A)σ`, where `σ` is
a most general unifier of `A` and `B`, `Aσ ⊀ Lσ` for every literal `L` of `C`, and nothing is
selected in `C ∨ A ∨ B`. -/
def IsOrderedFactor (ord : AtomOrdering L) (sel : SelectionFunction L) (P R : Clause L) :
    Prop :=
  ∃ (C : Clause L) (A B : Atom L) (σ : Substitution L),
    P = .pos A ::ₘ .pos B ::ₘ C ∧
    IsMGUOfAtoms σ A B ∧
    (∀ l ∈ C, ¬ ord.LitGt (l.subst σ) (Literal.pos (A.subst σ))) ∧
    sel.sel P = 0 ∧
    R = Clause.subst (.pos A ::ₘ C) σ

/-- **A resolution calculus with its orderings and saturation.** The literal and clause orderings
it uses, the operator sending a clause set `N` to the conclusions of its inferences with premises
in `N`, and the saturation predicate. -/
structure ResolutionCalculus (L : FirstOrder.Language.{u, v}) where
  /-- The ordering on literals. -/
  litGt : Literal L → Literal L → Prop
  /-- The ordering on clauses. -/
  clauseGt : Clause L → Clause L → Prop
  /-- The conclusions of inferences with premises in a clause set. -/
  conclusions : Set (Clause L) → Set (Clause L)
  /-- Saturated clause sets. -/
  Saturated : Set (Clause L) → Prop

/-- **Conclusions of ordered resolution with selection.** The set `Res^≻_sel(N)` of conclusions
of ordered resolution and ordered factorization with selection whose premises lie in `N`. -/
def resSelConclusions (ord : AtomOrdering L) (sel : SelectionFunction L) (N : Set (Clause L)) :
    Set (Clause L) :=
  {R | (∃ P₁ ∈ N, ∃ P₂ ∈ N, IsOrderedResolvent ord sel P₁ P₂ R) ∨
    ∃ P ∈ N, IsOrderedFactor ord sel P R}

/-- **The calculus `Res^≻_sel`.** For an admissible atom ordering `≻` and a selection function
`sel`: the literal ordering `[¬]A ≻ [¬]B` if `A ≻ B` and `¬A ≻ A`; the clause ordering, its
multiset extension; the conclusions `Res^≻_sel(N)` of ordered resolution and ordered
factorization with selection with premises in `N`; and saturation, `Res^≻_sel(N) ⊆ N`.

Source: U. Waldmann, *Automated Reasoning*, lecture notes, Max Planck Institute for Informatics,
winter semester 2019/20, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf: the
literal and clause orderings, Section 3.10, p. 66; stability under substitutions, the
non-ground ordering restrictions, selection functions and the calculus with its non-ground
inference rules, Section 3.13, pp. 82–84; saturation, Corollary 3.41, p. 85. The renaming
apart of premises and reading selection on the premises themselves are made explicit here. -/
def resSel (ord : AtomOrdering L) (sel : SelectionFunction L) : ResolutionCalculus L where
  litGt := ord.LitGt
  clauseGt := ord.ClauseGt
  conclusions := resSelConclusions ord sel
  Saturated N := resSelConclusions ord sel N ⊆ N

end Cslib.AutomatedReasoning.OrderedResolution
