/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.BottomUp

/-! # Tests for bottom-up finite tree automata -/

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)
open BottomUpTreeAutomaton

private inductive Sym : ℕ → Type where
  | a : Sym 0
  | b : Sym 0
  | fork : Sym 2

private abbrev L : Language where
  Functions := Sym
  Relations := fun _ ↦ Empty

private instance : Finite (Symbol L) := by
  let decode : Fin 3 → Symbol L :=
    Fin.cases ⟨0, Sym.a⟩ (Fin.cases ⟨0, Sym.b⟩ (fun _ ↦ ⟨2, Sym.fork⟩))
  apply Finite.of_surjective decode
  rintro ⟨n, (f : Sym n)⟩
  cases f with
  | a => exact ⟨0, rfl⟩
  | b => exact ⟨1, rfl⟩
  | fork => exact ⟨2, rfl⟩

private def a : L.Term Empty := .func Sym.a Fin.elim0
private def b : L.Term Empty := .func Sym.b Fin.elim0
private def fork (l r : L.Term Empty) : L.Term Empty :=
  .func Sym.fork (Fin.cases l (fun _ ↦ r))

private def treeAut : BottomUpTreeAutomaton L Bool where
  final := {true}
  step f := match f with
    | Sym.a => fun _ q ↦ q = false
    | Sym.b => fun _ q ↦ q = true
    | Sym.fork => fun qs q ↦ qs 0 = false ∧ qs 1 = true ∧ q = true

private theorem run_a (q : Bool) :
    (∃ r, treeAut.IsRun a r ∧ r .root = q) ↔ q = false := by
  rw [a, exists_run_func_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨Fin.elim0, h, fun i ↦ Fin.elim0 i⟩⟩

private theorem run_b (q : Bool) :
    (∃ r, treeAut.IsRun b r ∧ r .root = q) ↔ q = true := by
  rw [b, exists_run_func_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨Fin.elim0, h, fun i ↦ Fin.elim0 i⟩⟩

-- The leaves have states false and true, in that order, and the parent becomes final.
example : fork a b ∈ treeAut.language := by
  rw [mem_language_iff]
  refine ⟨true, rfl, ?_⟩
  rw [fork, exists_run_func_iff]
  let qs : Fin 2 → Bool := Fin.cases false (fun _ ↦ true)
  refine ⟨qs, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro i
  refine Fin.cases ?_ (fun _ ↦ ?_) i
  · exact (run_a false).2 rfl
  · exact (run_b true).2 rfl

-- The reversed tree has no run at all, not just no accepting run.
example (q : Bool) : ¬ ∃ r, treeAut.IsRun (fork b a) r ∧ r .root = q := by
  rw [fork, exists_run_func_iff]
  rintro ⟨qs, hstep, hc⟩
  have h₀ : qs 0 = false := hstep.1
  have h₁ : qs 0 = true := (run_b (qs 0)).1 (hc 0)
  exact Bool.noConfusion (h₁.symm.trans h₀)

-- A valid run ending in false does not accept: the final-state check matters.
example : a ∉ treeAut.language := by
  rw [mem_language_iff]
  rintro ⟨q, hq, hr⟩
  have ht : q = true := hq
  exact Bool.noConfusion (ht.symm.trans ((run_a q).1 hr))

private def nondet : BottomUpTreeAutomaton L Bool where
  final := Set.univ
  step _ _ _ := True

-- Even the nullary node can have two different labelings in a nondeterministic automaton.
example : ∃ r s, nondet.IsRun a r ∧ nondet.IsRun a s ∧ r ≠ s := by
  have runAt (q : Bool) : ∃ r, nondet.IsRun a r ∧ r .root = q := by
    rw [a, exists_run_func_iff]
    exact ⟨Fin.elim0, trivial, fun i ↦ Fin.elim0 i⟩
  obtain ⟨r, hr, hr₀⟩ := runAt false
  obtain ⟨s, hs, hs₀⟩ := runAt true
  exact ⟨r, s, hr, hs, fun h ↦ Bool.noConfusion (hr₀.symm.trans ((congrFun h .root).trans hs₀))⟩

-- Clients of determinism and recognizability need not unfold either predicate.
example {t : L.Term Empty} {r s : GroundTreePosition t → Bool}
    (hr : treeAut.IsRun t r) (hs : treeAut.IsRun t s) : r = s := by
  apply (deterministic_of_step treeAut ?_).run_unique hr hs
  intro n f qs q q' h h'
  change Sym n at f
  cases f with
  | a => exact (show q = false from h).trans (show q' = false from h').symm
  | b => exact (show q = true from h).trans (show q' = true from h').symm
  | fork => exact h.2.2.trans h'.2.2.symm

example : IsRecognizable treeAut.language := isRecognizable_language treeAut

end Cslib.Automata
