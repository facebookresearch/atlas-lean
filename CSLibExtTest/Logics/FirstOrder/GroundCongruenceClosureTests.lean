/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.GroundCongruenceClosure

/-!
# Tests for the congruence closure of ground equations

The signature has constants `a`, `b` and a unary symbol `f`. The tests check the subterm
relation and the subterm set, propagation from `a = b` to `f(a) = f(b)` when both applications
lie in the term set, exclusion of an equation with an endpoint outside the term set, a
satisfiable disequation, and the rejection of one pair asserted both equal and unequal.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open Cslib.Logic.GroundCongruence

namespace CSLibExtTest.Logics.FirstOrder.GroundCongruenceClosure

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

private theorem fa_ne_a : fa ≠ a := by
  intro h; cases h

private theorem fa_ne_b : fa ≠ b := by
  intro h; cases h

/-! ### Subterms -/

example : IsSubterm a fa := IsSubterm.arg (L := lang) Sym.f ![a] 0

example : a ∈ subtermSet {(fa, fb)} ∅ :=
  ⟨(fa, fb), Or.inl rfl, Or.inl (IsSubterm.arg (L := lang) Sym.f ![a] 0)⟩

example : fb ∈ subtermSet {(fa, fb)} ∅ :=
  ⟨(fa, fb), Or.inl rfl, Or.inr (IsSubterm.refl fb)⟩

/-! ### Congruence propagation -/

/-- From `a = b`, the closure on `{a, b, f(a), f(b)}` relates `f(a)` and `f(b)`. -/
example : CongClosureOn {a, b, fa, fb} {(a, b)} fa fb := by
  refine CongClosureOn.congr (L := lang) (f := (Sym.f : lang.Functions 1)) (u := ![a])
    (v := ![b]) (fun i => ?_) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  rw [Fin.fin_one_eq_zero i]
  exact CongClosureOn.hyp rfl (Or.inl rfl) (Or.inr (Or.inl rfl))

/-! ### An endpoint outside the term set -/

/-- The equation `b = f(a)` has the endpoint `f(a)` outside `{a, b}`, so the closure does not
contain it, although it contains `a = b`. -/
example : CongClosureOn {a, b} {(a, b), (b, fa)} a b ∧
    ¬ CongClosureOn {a, b} {(a, b), (b, fa)} b fa := by
  refine ⟨CongClosureOn.hyp (Or.inl rfl) (Or.inl rfl) (Or.inr rfl), fun h => ?_⟩
  have := h.mem.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h'
  · exact fa_ne_a h'
  · exact fa_ne_b h'

/-! ### Satisfiability -/

/-- `a ≠ b` is satisfiable, with no equations: take `Bool` with `a ↦ false`, `b ↦ true` and
`f` the identity. -/
example : Satisfiable.{0, 0, 0} (∅ : Set (lang.Term Empty × lang.Term Empty)) {(a, b)} := by
  let S : lang.Structure Bool :=
    { funMap := fun {n} s xs => match n, s, xs with
        | _, Sym.a, _ => false
        | _, Sym.b, _ => true
        | _, Sym.f, xs => xs 0
      RelMap := fun r _ => (r : Empty).elim }
  refine ⟨Bool, S, ⟨false⟩, by simp, ?_⟩
  simp only [Set.mem_singleton_iff, forall_eq]
  decide

/-- The same pair asserted both equal and unequal is unsatisfiable. -/
example : ¬ Satisfiable.{0, 0, 0} {(a, b)} {(a, b)} := by
  rintro ⟨M, _, _, hE, hD⟩
  exact hD (a, b) rfl (hE (a, b) rfl)

end CSLibExtTest.Logics.FirstOrder.GroundCongruenceClosure
