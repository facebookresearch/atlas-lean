/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.GroundCongruenceClosureDecides

/-!
# Tests for the congruence-closure decision of ground equalities

The signature has constants `a`, `b` and a unary symbol `f`. The tests decide two
conjunctions with `congruence_closure_decides_ground_equalities`: `a = b ∧ f(a) ≠ f(b)` is
unsatisfiable, because the closure on its subterms relates `f(a)` and `f(b)`; and `a ≠ b`
is satisfiable in a carrier of universe `1`, because the closure of no equations relates
only equal terms.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open Cslib.Logic.GroundCongruence Cslib.Logic.CongruenceClosureWanted

namespace CSLibExtTest.Logics.FirstOrder.GroundCongruenceClosureDecides

/-- Function symbols: constants `a`, `b` and a unary `f`. -/
private inductive Sym : ℕ → Type
  | a : Sym 0
  | b : Sym 0
  | f : Sym 1

private def lang : Language.{0, 0} where
  Functions := Sym
  Relations _ := Empty

private def a : lang.Term Empty := .func Sym.a ![]
private def b : lang.Term Empty := .func Sym.b ![]
private def fa : lang.Term Empty := .func (Sym.f : lang.Functions 1) ![a]
private def fb : lang.Term Empty := .func (Sym.f : lang.Functions 1) ![b]

/-- `a = b ∧ f(a) ≠ f(b)` is unsatisfiable: the closure on the subterms relates `f(a)` and
`f(b)`. -/
example : ¬ Satisfiable.{0, 0, 0} {(a, b)} {(fa, fb)} := by
  rw [congruence_closure_decides_ground_equalities (Set.finite_singleton _)
    (Set.finite_singleton _)]
  intro h
  have hmem (t : lang.Term Empty) (p : lang.Term Empty × lang.Term Empty)
      (hp : p ∈ ({(a, b)} ∪ {(fa, fb)} : Set _)) (ht : IsSubterm t p.1 ∨ IsSubterm t p.2) :
      t ∈ subtermSet {(a, b)} {(fa, fb)} := ⟨p, hp, ht⟩
  have hfa := hmem fa (fa, fb) (Or.inr rfl) (Or.inl (IsSubterm.refl _))
  have hfb := hmem fb (fa, fb) (Or.inr rfl) (Or.inr (IsSubterm.refl _))
  have ha := hmem a (a, b) (Or.inl rfl) (Or.inl (IsSubterm.refl _))
  have hb := hmem b (a, b) (Or.inl rfl) (Or.inr (IsSubterm.refl _))
  refine h fa fb rfl (CongClosureOn.congr (L := lang) (f := (Sym.f : lang.Functions 1))
    (u := ![a]) (v := ![b]) (fun i => ?_) hfa hfb)
  rw [Fin.fin_one_eq_zero i]
  exact CongClosureOn.hyp rfl ha hb

/-- With no equations, the congruence closure relates only equal terms. -/
private theorem eq_of_congClosureOn_empty {S : Set (lang.Term Empty)} {s t : lang.Term Empty}
    (h : CongClosureOn S ∅ s t) : s = t := by
  induction h with
  | hyp h => exact h.elim
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ _ _ ih => exact congrArg _ (funext ih)

/-- `a ≠ b` is satisfiable, in a carrier of universe `1`. -/
example : Satisfiable.{0, 0, 1} (∅ : Set (lang.Term Empty × lang.Term Empty)) {(a, b)} := by
  rw [congruence_closure_decides_ground_equalities Set.finite_empty (Set.finite_singleton _)]
  rintro s t hst h
  cases hst
  exact absurd (eq_of_congClosureOn_empty h) (by intro h; cases h)

end CSLibExtTest.Logics.FirstOrder.GroundCongruenceClosureDecides
