/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Function

/-!
# Logic of functional dependence

A dependence model interprets relational symbols and specifies which assignments are admissible.
The dependence modality ranges over admissible assignments that agree on a set of variables;
the dependence atom asks whether those assignments also agree on a specified variable. The
independence extension compares the attainable restrictions with and without the agreement
requirement.

See Baltag and van Benthem, [*A simple logic of functional dependence*](https://arxiv.org/abs/2103.14946v1),
Definitions 2.1–2.2 and 3.1–3.2, and Section 6.
-/

@[expose] public section

namespace LFD

universe u v w

/-- A dependence model over variables `V`, relation symbols `R`, and carrier `O`. -/
structure Model (V : Type u) (R : ℕ → Type v) (O : Type w) where
  /-- The object domain is nonempty. -/
  nonempty : Nonempty O
  /-- Interpretation of each relation symbol at its own arity. -/
  interp : ∀ {n : ℕ}, R n → (Fin n → O) → Prop
  /-- The assignments at which a formula can be evaluated. -/
  admissible : Set (V → O)

namespace Model

variable {V : Type u} {R : ℕ → Type v} {O : Type w}

/-- A full dependence model permits every assignment. -/
def IsFull (M : Model V R O) : Prop := M.admissible = Set.univ

/-- The value of `y` is determined by the values of `X` at the assignment `s`. -/
def DependsAt (M : Model V R O) (s : M.admissible) (X : Set V) (y : V) : Prop :=
  ∀ t : M.admissible, Set.EqOn s.val t.val X → s.val y = t.val y

/-- The restrictions to `Y` attainable by admissible assignments agreeing with `s` on `X`. -/
def information (M : Model V R O) (s : M.admissible) (X Y : Set V) : Set (Y → O) :=
  (fun (t : V → O) (y : Y) ↦ t y) '' {t | t ∈ M.admissible ∧ Set.EqOn s.val t X}

/-- Fixing the values of `X` at `s` does not restrict the attainable values of `Y`. -/
def IndependentAt (M : Model V R O) (s : M.admissible) (X Y : Set V) : Prop :=
  M.information s X Y = M.information s ∅ Y

end Model

/-- LFD formulas, with independence atoms permitted only when the Boolean flag is true. -/
inductive Formula (V : Type u) (R : ℕ → Type v) : Bool → Type (max u v)
  | atom {i : Bool} {n : ℕ} : R n → (Fin n → V) → Formula V R i
  | neg {i : Bool} : Formula V R i → Formula V R i
  | conj {i : Bool} : Formula V R i → Formula V R i → Formula V R i
  | modal {i : Bool} : Finset V → Formula V R i → Formula V R i
  | depend {i : Bool} : Finset V → V → Formula V R i
  | independent : Finset V → V → Formula V R true

namespace Formula

variable {V : Type u} {R : ℕ → Type v} {i : Bool}

/-- Truth of a formula at an admissible assignment of the model. -/
def realize {O : Type w} (M : Model V R O) : ∀ {i : Bool}, M.admissible → Formula V R i → Prop
  | _, s, .atom r xs => M.interp r (fun j ↦ s.val (xs j))
  | _, s, .neg φ => ¬ realize M s φ
  | _, s, .conj φ ψ => realize M s φ ∧ realize M s ψ
  | _, s, .modal X φ => ∀ t : M.admissible, Set.EqOn s.val t.val ↑X → realize M t φ
  | _, s, .depend X y => M.DependsAt s ↑X y
  | _, s, .independent X y => M.IndependentAt s ↑X {y}

/-- The empty set of variables gives the universal modality over all admissible assignments. -/
theorem realize_modal_empty {O : Type w} (M : Model V R O) (s : M.admissible)
    (φ : Formula V R i) : realize M s (.modal ∅ φ) ↔ ∀ t : M.admissible, realize M t φ := by
  simp [realize, Set.EqOn]

/-- Validity quantifies over all dependence models in the object universe and their assignments. -/
def Valid (φ : Formula V R i) : Prop :=
  ∀ (O : Type w) (M : Model V R O) (s : M.admissible), realize M s φ

end Formula
end LFD
