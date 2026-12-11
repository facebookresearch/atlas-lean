/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.HerbrandModels

/-!
# Tests for Herbrand models of equality-free clauses

These examples apply
`MathlibExt.Logic.HerbrandModelsWanted.herbrand_model_iff_isSatisfiable` to a language
with a constant, a unary function, and a unary relation. A Boolean model satisfies
positive and negative literals and a disjunction with a variable. Contradictory
literals and an empty clause give unsatisfiable nonempty clause sets.

Sources: U. Waldmann, *Automated Reasoning*, lecture notes, 2019/20, §§3.7 and 3.11,
Theorem 3.35, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, second edition, Springer, 1996.
-/

@[expose] public section

namespace MathlibExtTest.Logic.HerbrandModels

open FirstOrder FirstOrder.Language MathlibExt.Logic.HerbrandModelsWanted

private inductive Func : ℕ → Type
  | constant : Func 0
  | successor : Func 1

private inductive Rel : ℕ → Type
  | predicate : Rel 1

private def language : Language := ⟨Func, Rel⟩

private instance : Nonempty language.Constants := ⟨Func.constant⟩

private def constant {α : Type} : language.Term α := Term.func Func.constant Fin.elim0

private def successor {α : Type} (t : language.Term α) : language.Term α :=
  Term.func Func.successor (fun _ => t)

private def atom (t : language.Term (Fin 1)) : language.Formula (Fin 1) :=
  Relations.formula (L := language) Rel.predicate (fun _ => t)

private def positive : language.Formula (Fin 1) := [atom constant].foldr (· ⊔ ·) ⊥

private def negative : language.Formula (Fin 1) :=
  [(atom (successor constant)).not].foldr (· ⊔ ·) ⊥

private def alternating : language.Formula (Fin 1) :=
  [atom (Term.var 0), atom (successor (Term.var 0))].foldr (· ⊔ ·) ⊥

private def clauses : Set (Σ n : ℕ, language.Formula (Fin n)) :=
  {⟨1, positive⟩, ⟨1, negative⟩, ⟨1, alternating⟩}

private theorem atom_literal (t : language.Term (Fin 1)) : IsEqualityFreeLiteral (atom t) :=
  ⟨1, Rel.predicate, fun _ => t, Or.inl rfl⟩

private theorem not_atom_literal (t : language.Term (Fin 1)) :
    IsEqualityFreeLiteral (atom t).not :=
  ⟨1, Rel.predicate, fun _ => t, Or.inr rfl⟩

private theorem clauses_equalityFree : ∀ c ∈ clauses, IsEqualityFreeClause c.2 := by
  intro c hc
  simp only [clauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  · refine ⟨[atom constant], ?_, rfl⟩
    simpa only [List.mem_singleton, forall_eq] using atom_literal constant
  · refine ⟨[(atom (successor constant)).not], ?_, rfl⟩
    simpa only [List.mem_singleton, forall_eq] using not_atom_literal (successor constant)
  · refine ⟨[atom (Term.var 0), atom (successor (Term.var 0))], ?_, rfl⟩
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl
    · exact atom_literal _
    · exact atom_literal _

private instance boolStructure : language.Structure Bool where
  funMap
    | .constant, _ => false
    | .successor, xs => !(xs 0)
  RelMap
    | .predicate, xs => xs 0 = false

private theorem bool_models : Bool ⊨ universalClosureTheory language clauses := by
  apply (Theory.model_iff _).mpr
  rintro _ ⟨c, hc, rfl⟩
  simp only [clauses, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  all_goals
    simp only [Sentence.Realize, BoundedFormula.realize_alls,
      Formula.realize_relabel_sumInr, Nat.add_zero]
    intro ρ
  · simp only [positive, List.foldr_cons, List.foldr_nil, Formula.realize_sup,
      Formula.realize_bot, or_false, atom]
    change false = false
    rfl
  · simp only [negative, List.foldr_cons, List.foldr_nil, Formula.realize_sup,
      Formula.realize_bot, or_false, Formula.realize_not, atom]
    change ¬true = false
    decide
  · simp only [alternating, List.foldr_cons, List.foldr_nil, Formula.realize_sup,
      Formula.realize_bot, or_false, atom]
    change ρ 0 = false ∨ Bool.not (ρ 0) = false
    cases ρ 0 <;> decide

example : ∃ herbrand : language.Structure (language.Term Empty),
    letI := herbrand
    (language.Term Empty) ⊨ universalClosureTheory language clauses ∧
      (successor constant : language.Term Empty).realize Empty.elim =
        (successor constant : language.Term Empty) := by
  have hs : (universalClosureTheory language clauses).IsSatisfiable := by
    let := bool_models
    exact Theory.Model.isSatisfiable Bool
  obtain ⟨herbrand, hmodel, hself⟩ :=
    (herbrand_model_iff_isSatisfiable language clauses clauses_equalityFree).mp hs
  exact ⟨herbrand, hmodel, hself _⟩

private def contradictory : Set (Σ n : ℕ, language.Formula (Fin n)) :=
  {⟨1, positive⟩, ⟨1, [(atom constant).not].foldr (· ⊔ ·) ⊥⟩}

private theorem contradictory_equalityFree :
    ∀ c ∈ contradictory, IsEqualityFreeClause c.2 := by
  intro c hc
  simp only [contradictory, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · exact clauses_equalityFree ⟨1, positive⟩ (by simp [clauses])
  · refine ⟨[(atom constant).not], ?_, rfl⟩
    simpa only [List.mem_singleton, forall_eq] using not_atom_literal constant

private theorem contradictory_unsatisfiable :
    ¬(universalClosureTheory language contradictory).IsSatisfiable := by
  rintro ⟨M⟩
  have hcp : (⟨1, positive⟩ : Σ n : ℕ, language.Formula (Fin n)) ∈ contradictory := by
    simp [contradictory]
  have hcn : (⟨1, [(atom constant).not].foldr (· ⊔ ·) ⊥⟩ :
      Σ n : ℕ, language.Formula (Fin n)) ∈ contradictory := by
    simp [contradictory]
  have hp : M ⊨ (BoundedFormula.relabel Sum.inr positive).alls :=
    (universalClosureTheory language contradictory).realize_sentence_of_mem
      (Set.mem_image_of_mem _ hcp)
  have hn : M ⊨ (BoundedFormula.relabel Sum.inr
      ([(atom constant).not].foldr (· ⊔ ·) ⊥)).alls :=
    (universalClosureTheory language contradictory).realize_sentence_of_mem
      (Set.mem_image_of_mem _ hcn)
  have hp' : ∀ ρ : Fin 1 → M, (atom constant).Realize ρ := by
    simpa only [Sentence.Realize, BoundedFormula.realize_alls, Nat.add_zero,
      Formula.realize_relabel_sumInr, positive, List.foldr_cons, List.foldr_nil,
      Formula.realize_sup, Formula.realize_bot, or_false] using hp
  have hn' : ∀ ρ : Fin 1 → M, ¬(atom constant).Realize ρ := by
    simpa only [Sentence.Realize, BoundedFormula.realize_alls, Nat.add_zero,
      Formula.realize_relabel_sumInr, List.foldr_cons, List.foldr_nil,
      Formula.realize_sup, Formula.realize_bot, or_false, Formula.realize_not] using hn
  exact hn' (fun _ => Classical.choice inferInstance) (hp' _)

example : ¬∃ herbrand : language.Structure (language.Term Empty),
    letI := herbrand
    (language.Term Empty) ⊨ universalClosureTheory language contradictory ∧
      ∀ t : language.Term Empty, t.realize Empty.elim = t := by
  exact fun h => contradictory_unsatisfiable
    ((herbrand_model_iff_isSatisfiable language contradictory
      contradictory_equalityFree).mpr h)

private def withEmptyClause : Set (Σ n : ℕ, language.Formula (Fin n)) :=
  insert ⟨1, (⊥ : language.Formula (Fin 1))⟩ clauses

example : ¬∃ herbrand : language.Structure (language.Term Empty),
    letI := herbrand
    (language.Term Empty) ⊨ universalClosureTheory language withEmptyClause ∧
      ∀ t : language.Term Empty, t.realize Empty.elim = t := by
  have heq : ∀ c ∈ withEmptyClause, IsEqualityFreeClause c.2 := by
    intro c hc
    rcases hc with rfl | hc
    · exact ⟨[], by simp, rfl⟩
    · exact clauses_equalityFree c hc
  intro h
  obtain ⟨M⟩ := (herbrand_model_iff_isSatisfiable language withEmptyClause heq).mpr h
  have hf : M ⊨ (BoundedFormula.relabel Sum.inr (⊥ : language.Formula (Fin 1))).alls :=
    (universalClosureTheory language withEmptyClause).realize_sentence_of_mem
      (Set.mem_image_of_mem _ (Set.mem_insert _ _))
  have hf' : ∀ _ : Fin 1 → M, False := by
    simpa only [Sentence.Realize, BoundedFormula.realize_alls, Nat.add_zero,
      Formula.realize_relabel_sumInr, Formula.realize_bot] using hf
  exact hf' (fun _ => Classical.choice inferInstance)

end MathlibExtTest.Logic.HerbrandModels
