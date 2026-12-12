/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.ModelTheory.Basic

/-!
# Logic of functional dependence

A dependence model is a first-order structure together with a set of admissible assignments.
The syntax uses only the relation symbols of the language, not its function symbols.
The dependence modality ranges over admissible assignments that agree on a set of variables;
the dependence atom asks whether those assignments also agree on a specified variable. The
independence extension compares the attainable restrictions with and without the agreement
requirement.

See Baltag and van Benthem, [*A simple logic of functional dependence*][lfd],
Definitions 2.1–2.2 and 3.1–3.2, and Section 6.

[lfd]: https://arxiv.org/abs/2103.14946v1
-/

@[expose] public section

namespace LFD

open FirstOrder

universe u v w z

/-- A first-order structure for `L` on a nonempty carrier `O`, with a selected set of
admissible assignments of objects to the variables `V`.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*, J. Philos.
Logic 50 (2021), read as arXiv:2103.14946v1, Definition 2.1, for a relational vocabulary; the
source does not require the domain to be nonempty. -/
structure Model (V : Type u) (L : Language.{v, w}) (O : Type z) where
  /-- The object domain is nonempty. -/
  nonempty : Nonempty O
  /-- The first-order interpretation, of which LFD uses the relation symbols. -/
  toStructure : L.Structure O
  /-- The assignments at which a formula can be evaluated. -/
  admissible : Set (V → O)

namespace Model

variable {V : Type u} {L : Language.{v, w}} {O : Type z}

/-- A full dependence model permits every assignment.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Definition 2.1. -/
def IsFull (M : Model V L O) : Prop := M.admissible = Set.univ

/-- The value of `y` is determined by the values of `X` at the assignment `s`: every admissible
assignment agreeing with `s` on `X` also agrees with `s` at `y`.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Definition 2.2. -/
def DependsAt (M : Model V L O) (s : M.admissible) (X : Set V) (y : V) : Prop :=
  ∀ t : M.admissible, Set.EqOn s.val t.val X → s.val y = t.val y

/-- The restrictions to `Y` attainable by admissible assignments agreeing with `s` on `X`.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Definition 6.7. -/
def information (M : Model V L O) (s : M.admissible) (X Y : Set V) : Set (Y → O) :=
  Set.domRestrict Y '' {t | t ∈ M.admissible ∧ Set.EqOn s.val t X}

/-- Fixing the values of `X` at `s` leaves the set of jointly attainable restrictions to `Y`
the same as in the whole set of admissible assignments.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Definition 6.8. -/
def IndependentAt (M : Model V L O) (s : M.admissible) (X Y : Set V) : Prop :=
  M.information s X Y = M.information s ∅ Y

end Model

/-- LFD formulas with relation atoms applied directly to variables, negation, conjunction,
and dependence modalities and atoms over finite sets of variables. The Boolean flag also
allows independence atoms of a variable from a finite set of variables when it is true.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Definition 3.1, and Section 6.3 for the independence atoms of LFDI. -/
inductive Formula (V : Type u) (L : Language.{v, w}) : Bool → Type (max u w)
  | atom {i : Bool} {n : ℕ} : L.Relations n → (Fin n → V) → Formula V L i
  | neg {i : Bool} : Formula V L i → Formula V L i
  | conj {i : Bool} : Formula V L i → Formula V L i → Formula V L i
  | modal {i : Bool} : Finset V → Formula V L i → Formula V L i
  | depend {i : Bool} : Finset V → V → Formula V L i
  | independent : Finset V → V → Formula V L true

namespace Formula

variable {V : Type u} {L : Language.{v, w}} {i : Bool}

/-- Truth at an admissible assignment `s`. A relation atom holds when the structure interprets
the relation as holding of the values `s` assigns to its variables, and negation and conjunction
have their propositional meanings. The modality over `X` requires its argument to hold at every
admissible assignment agreeing with `s` on `X`. The dependence atom over `X` and `y` holds when
every admissible assignment agreeing with `s` on `X` also agrees with `s` at `y`. The
independence atom over `X` and `y` holds when every value of `y` at an admissible assignment is
also its value at some admissible assignment agreeing with `s` on `X`.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Definition 3.2, and Definition 6.8 for the independence atoms. -/
def Realize {O : Type z} (M : Model V L O) : ∀ {i : Bool}, M.admissible → Formula V L i → Prop
  | _, s, .atom r xs => @Language.Structure.RelMap L O M.toStructure _ r (fun j ↦ s.val (xs j))
  | _, s, .neg φ => ¬ Realize M s φ
  | _, s, .conj φ ψ => Realize M s φ ∧ Realize M s ψ
  | _, s, .modal X φ => ∀ t : M.admissible, Set.EqOn s.val t.val ↑X → Realize M t φ
  | _, s, .depend X y => M.DependsAt s ↑X y
  | _, s, .independent X y => M.IndependentAt s ↑X {y}

/-- The empty set of variables gives the universal modality over all admissible assignments.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Section 3.1, abbreviation (a) and its truth condition. -/
theorem realize_modal_empty {O : Type z} (M : Model V L O) (s : M.admissible)
    (φ : Formula V L i) : Realize M s (.modal ∅ φ) ↔ ∀ t : M.admissible, Realize M t φ := by
  simp [Realize, Set.EqOn]

/-- A formula is valid when it is true at every admissible assignment of every dependence model
on a carrier in the chosen universe.

Source: A. Baltag and J. van Benthem, *A simple logic of functional dependence*,
arXiv:2103.14946v1, Section 3.1, validity on all dependence models. -/
def Valid (φ : Formula V L i) : Prop :=
  ∀ (O : Type z) (M : Model V L O) (s : M.admissible), Realize M s φ

end Formula
end LFD
