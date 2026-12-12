/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.ForwardAssignment

/-!
# Consumer tests for assignment and its forward postcondition formula

The assignment relation relates every store to its update. For a true precondition and a
variable on the right of `x := y`, the forward postcondition formula, with a fresh old-value
variable `z`, holds at a store exactly when that store gives `x` and `y` the same value.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open Cslib.Logic.FOL (assignRel assignForward renameTerm realize_rename)

namespace CSLibExtTest.Logics.FirstOrder.ForwardAssignment

universe u v w

/-- The assignment relation relates a store to its update at `x`. -/
example {L : Language.{u, v}} {M : Type*} [L.Structure M] {α : Type w} [DecidableEq α]
    (x : α) (e : L.Term (α ⊕ Fin 0)) (s : α → M) :
    (s, Function.update s x (e.realize (Sum.elim s fun i => i.elim0))) ∈
      (assignRel x e : SetRel (α → M) (α → M)) :=
  rfl

/-- From a true precondition, `x := y` with a fresh old-value variable `z` gives a formula
that holds at a store exactly when the store gives `x` and `y` the same value. -/
example {L : Language.{u, v}} {M : Type*} [L.Structure M] {α : Type w} [DecidableEq α]
    (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y) (t : α → M) :
    (assignForward (⊤ : L.Formula α) (Term.var (Sum.inl y)) x z).Realize t ↔ t x = t y := by
  by_cases hyx : y = x
  · subst hyx
    simp only [assignForward, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_relabel, realize_rename,
      BoundedFormula.realize_top, true_and, BoundedFormula.realize_bdEqual, Term.realize_var,
      Term.realize_relabel, renameTerm, Function.comp_apply, Sum.map_inl, Sum.elim_inl,
      Sum.elim_inr, Function.update_self]
    exact iff_true_intro ⟨t y, rfl⟩
  · simp only [assignForward, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_relabel, realize_rename,
      BoundedFormula.realize_top, true_and, BoundedFormula.realize_bdEqual, Term.realize_var,
      Term.realize_relabel, renameTerm, Function.comp_apply, Sum.map_inl, Sum.elim_inl,
      Function.update_of_ne hyx, Function.update_of_ne (Ne.symm hzy), id_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨t x, h⟩⟩

end CSLibExtTest.Logics.FirstOrder.ForwardAssignment
