/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.AppliedPiCalculus.EquationalTheory

/-!
# Client tests for equational theories

The unary projection rewrite `f(x) → x` terminates and is deterministic. Check an actual reduction
beneath an application and the reachable normal form of `f(f(a))` for a rigid name `a`. Also check
the empty theory, a nullary symbol, and rejection of a growing rule and a rule with free names.
-/

namespace Cslib.AppliedPiCalculus.EquationalTheoryTests

open FirstOrder Function Relation
open Cslib.Semantics.Rewriting

private inductive Symbol : ℕ → Type
  | c : Symbol 0
  | f : Symbol 1

private def lang : Language := ⟨Symbol, fun _ ↦ Empty⟩

private instance : Finite (Σ n, lang.Functions n) := by
  refine Finite.of_surjective (fun b : Bool ↦ if b then ⟨1, Symbol.f⟩ else ⟨0, Symbol.c⟩) ?_
  rintro ⟨n, s⟩
  change Symbol n at s
  cases s
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private abbrev Msg := lang.Term (Unit ⊕ Unit)

private def x : Msg := .var (.inl ())

private def a : Msg := .var (.inr ())

private def c : lang.Constants := Symbol.c

private def f (t : Msg) : Msg := .func Symbol.f (fun _ ↦ t)

private def proj : Set (Msg × Msg) := {(f x, x)}

private def send (t : Msg) : Substitution lang Unit Unit := ⟨fun _ ↦ t, Set.toFinite _⟩

-- Substitution replaces the variable but fixes the rigid name.
example : (send c.term).apply (f x) = f c.term ∧ (send c.term).apply (f a) = f a :=
  ⟨rfl, rfl⟩

private theorem proj_root (t : Msg) : ContextualRewrite proj (f t) t :=
  .root (show (f x, x) ∈ proj from Set.mem_singleton _) (send t)

private theorem proj_under (t : Msg) : ContextualRewrite proj (f (f t)) (f t) := by
  have h := ContextualRewrite.arg Symbol.f (fun _ ↦ t) 0 (proj_root t)
  simp only [update_eq_const_of_subsingleton] at h
  exact h

-- In this unary signature, every projection step removes exactly one `f`.
private theorem proj_source {s t : Msg} (h : ContextualRewrite proj s t) : s = f t := by
  induction h with
  | root hm σ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    rfl
  | arg g ts i _ ih =>
    change Symbol _ at g
    cases g with
    | c => exact Fin.elim0 i
    | f =>
      simp only [update_eq_const_of_subsingleton]
      exact congrArg f ih

private def height : Msg → ℕ
  | .var _ => 0
  | .func Symbol.c _ => 0
  | .func Symbol.f ts => height (ts 0) + 1

private theorem proj_terminating : Terminating (ContextualRewrite proj) := by
  apply (measure height).wf.mono
  intro t s h
  rw [proj_source h]
  exact Nat.lt_succ_self _

private theorem proj_convergent : IsConvergentSubtermTheory proj := by
  refine ⟨Set.finite_singleton _, ?_, ?_, proj_terminating, ?_⟩
  · intro l r hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    exact ⟨⟨.func Symbol.f (fun _ ↦ .var ()), rfl⟩, ⟨.var (), rfl⟩⟩
  · intro l r hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    change ProperSubterm x (.func Symbol.f (fun _ ↦ x)) ∨ _
    exact .inl (.arg Symbol.f (fun _ ↦ x) 0)
  · apply Relation.RightUnique.to_confluent
    intro s t u hst hsu
    have heq : f t = f u := (proj_source hst).symm.trans (proj_source hsu)
    exact congrFun (eq_of_heq (Language.Term.func.inj heq).2.2) 0

private theorem var_normal (v : Unit ⊕ Unit) :
    Normal (ContextualRewrite proj) (.var v) := by
  rintro ⟨t, h⟩
  have hs := proj_source h
  simp [f] at hs

-- These certificates are independent of the comparison theorem.
private theorem nested_normal : NormalForm (ContextualRewrite proj) (f (f a)) a := by
  have h := Cslib.Semantics.Rewriting.Normal.normalForm (var_normal (.inr ()))
  exact (h.prepend_step (proj_root a)).prepend_step (proj_under a)

example : NormalForm (ContextualRewrite proj) (f x) x :=
  (Cslib.Semantics.Rewriting.Normal.normalForm (var_normal (.inl ()))).prepend_step (proj_root x)

example : EqModulo proj (f (f a)) a := nested_normal.convertible

-- Client check: the abstract normalizer returns the independently certified normal form.
example : (Normalizer.ofTerminating proj_terminating).run (f (f a)) = a :=
  (Normalizer.ofTerminating proj_terminating).run_eq_of_normalForm proj_convergent.confluent
    nested_normal

example : EqModulo proj a (f (f a)) := by
  apply (eqModulo_iff_normalForm_eq proj_convergent a (f (f a))).mpr
  rw [(Normalizer.ofTerminating proj_terminating).run_eq_of_normal nested_normal.normal,
    (Normalizer.ofTerminating proj_terminating).run_eq_of_normalForm proj_convergent.confluent
      nested_normal]

private theorem no_empty_step {s t : Msg} (h : ContextualRewrite ∅ s t) : False := by
  induction h with
  | root hm _ => exact hm
  | arg _ _ _ _ ih => exact ih

example : IsConvergentSubtermTheory (∅ : Set (Msg × Msg)) := by
  refine ⟨Set.finite_empty, ?_, ?_, ?_, ?_⟩
  · intro _ _ h
    exact h.elim
  · intro _ _ h
    exact h.elim
  · exact ⟨fun _ ↦ .intro _ fun _ h ↦ (no_empty_step h).elim⟩
  · apply Relation.RightUnique.to_confluent
    intro _ _ _ h _
    exact (no_empty_step h).elim

example : ¬ EqModulo (∅ : Set (Msg × Msg)) a c.term := by
  intro h
  have heq : a = c.term :=
    EqvGen.eqvGen_le (r' := Eq) (fun _ _ hs ↦ (no_empty_step hs).elim) _ _ h
  cases heq

private theorem properSubterm_not_leaf {s t : Msg} (h : ProperSubterm s t) (v : Unit ⊕ Unit) :
    t ≠ .var v := by
  cases h <;> simp

-- The rule `f(a) → a` fails the name-free requirement, not the proper-subterm test.
example : ¬ IsConvergentSubtermTheory ({(f a, a)} : Set (Msg × Msg)) := by
  intro h
  obtain ⟨q, hq⟩ := (h.name_free (Set.mem_singleton (f a, a))).2
  cases q <;> simp [a] at hq

-- The RHS of `x → f(x)` is neither a proper subterm of `x` nor a nullary symbol.
example : ¬ IsConvergentSubtermTheory ({(x, f x)} : Set (Msg × Msg)) := by
  intro h
  rcases h.subterm_or_constant (Set.mem_singleton (x, f x)) with hs | ⟨d, hd⟩
  · exact properSubterm_not_leaf hs (.inl ()) rfl
  · exact Nat.zero_ne_one (Language.Term.func.inj hd).1

-- In the nullary-only signature, `false → true` uses the constant alternative, not a subterm.
private def nullaryLang : Language := ⟨fun n ↦ Nat.rec Bool (fun _ _ ↦ Empty) n, fun _ ↦ Empty⟩

private instance : Finite (Σ n, nullaryLang.Functions n) := by
  refine Finite.of_surjective (fun b : Bool ↦ ⟨0, b⟩) ?_
  rintro ⟨n, s⟩
  cases n with
  | zero => exact ⟨s, rfl⟩
  | succ n => exact Empty.elim s

private abbrev NullaryMsg := nullaryLang.Term (Unit ⊕ Unit)

private def bit (b : Bool) : NullaryMsg := Language.Constants.term (L := nullaryLang) b

private def bits : Set (NullaryMsg × NullaryMsg) := {(bit false, bit true)}

private theorem bits_step {s t : NullaryMsg} (h : ContextualRewrite bits s t) :
    s = bit false ∧ t = bit true := by
  cases h with
  | root hm σ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    exact ⟨σ.apply_constant false, σ.apply_constant true⟩
  | @arg k g ts i _ _ _ =>
    cases k with
    | zero => exact Fin.elim0 i
    | succ k => exact Empty.elim g

private theorem bit_nameFree (b : Bool) : ∃ p : nullaryLang.Term Unit, p.relabel Sum.inl = bit b := by
  refine ⟨Language.Constants.term (L := nullaryLang) b, ?_⟩
  exact congrArg (Language.Term.func (L := nullaryLang) (l := 0) b) (Subsingleton.elim _ _)

example : IsConvergentSubtermTheory bits := by
  refine ⟨Set.finite_singleton _, ?_, ?_, ?_, ?_⟩
  · intro l r hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    exact ⟨bit_nameFree false, bit_nameFree true⟩
  · intro l r hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hm)
    exact .inr ⟨true, rfl⟩
  · refine ⟨fun t ↦ .intro t fun s h ↦ .intro s fun u hu ↦ ?_⟩
    have heq := (bits_step hu).1.symm.trans (bits_step h).2
    exact (Bool.false_ne_true (eq_of_heq (Language.Term.func.inj heq).2.1)).elim
  · apply Relation.RightUnique.to_confluent
    intro _ _ _ h₁ h₂
    exact (bits_step h₁).2.trans (bits_step h₂).2.symm

end Cslib.AppliedPiCalculus.EquationalTheoryTests
