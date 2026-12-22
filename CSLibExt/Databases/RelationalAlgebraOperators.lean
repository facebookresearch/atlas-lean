/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.RelationalAlgebra

/-!
# The named relational algebra operators are not redundant

This file extends `CSLibExt.Databases.RelationalAlgebra` without changing it.

* `Expr.operators e`: the operators that occur in the query `e`.
* Invariants of queries that avoid an operator (and difference):
  `exists_card_le_of_operators_subset` (no join: the schema is no larger than a base schema),
  `exists_card_le_of_operators_subset'` (no projection: some base schema is no larger),
  `exists_mem_of_operators_subset` (no renaming: every attribute is a base attribute) and
  `exists_eval_eq_empty` (no union: the value is empty when some base relation is empty).
* `join_not_redundant`, `project_not_redundant`, `rename_not_redundant`,
  `union_not_redundant`: for each of join, projection, renaming and union, a schema and a query
  equivalent to no query that uses only the other operators among selection, projection,
  join, renaming and union.

Renaming is along permutations of the attributes, and queries have no constant relations.
Selection and the unnamed algebra are not treated here.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Exercise 4.29.
-/

@[expose] public section

namespace Cslib.Databases

namespace Expr

variable {N A D : Type*}

/-- The operators of relational algebra queries. -/
inductive Operator
  /-- Selection. -/
  | select
  /-- Projection. -/
  | project
  /-- Natural join. -/
  | join
  /-- Union. -/
  | union
  /-- Difference. -/
  | diff
  /-- Renaming. -/
  | rename
  deriving DecidableEq

/-- The operators that occur in a query. -/
def operators : Expr N A D → Finset Operator
  | rel _ => ∅
  | select _ e => insert .select e.operators
  | project _ e => insert .project e.operators
  | join e e' => insert .join (e.operators ∪ e'.operators)
  | union e e' => insert .union (e.operators ∪ e'.operators)
  | diff e e' => insert .diff (e.operators ∪ e'.operators)
  | rename _ e => insert .rename e.operators

private theorem subset_of_insert_subset {o : Operator} {s t : Finset Operator}
    (h : insert o s ⊆ t) : s ⊆ t :=
  (Finset.subset_insert o s).trans h

/-- Without join and difference, the schema of a query has at most as many attributes as the
schema of some base relation. -/
theorem exists_card_le_of_operators_subset [DecidableEq A]
    (sch : N → Finset A) :
    ∀ e : Expr N A D,
      e.operators ⊆ {Operator.select, Operator.project, Operator.union, Operator.rename} →
      ∀ {S : Finset A}, e.schema sch = some S → ∃ n, S.card ≤ (sch n).card
  | rel n, _, _, h => by
    cases h
    exact ⟨n, le_rfl⟩
  | select _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, h⟩ := h
    split_ifs at h with hc
    cases h
    exact exists_card_le_of_operators_subset sch e (subset_of_insert_subset he) h₀
  | project _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, h⟩ := h
    split_ifs at h with hT
    cases h
    obtain ⟨n, hn⟩ := exists_card_le_of_operators_subset sch e (subset_of_insert_subset he) h₀
    exact ⟨n, (Finset.card_le_card hT).trans hn⟩
  | join _ _, he, _, _ => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | union e _, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, S₁, -, h⟩ := h
    split_ifs at h with hS
    cases h
    exact exists_card_le_of_operators_subset sch e
      (Finset.union_subset_iff.mp (subset_of_insert_subset he)).1 h₀
  | diff _ _, he, _, _ => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | rename _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.map_eq_some_iff] at h
    obtain ⟨S₀, h₀, rfl⟩ := h
    obtain ⟨n, hn⟩ := exists_card_le_of_operators_subset sch e (subset_of_insert_subset he) h₀
    exact ⟨n, (Finset.card_map _).trans_le hn⟩

/-- Without projection and difference, the schema of some base relation has at most as many
attributes as the schema of a query. -/
theorem exists_card_le_of_operators_subset' [DecidableEq A]
    (sch : N → Finset A) :
    ∀ e : Expr N A D,
      e.operators ⊆ {Operator.select, Operator.join, Operator.union, Operator.rename} →
      ∀ {S : Finset A}, e.schema sch = some S → ∃ n, (sch n).card ≤ S.card
  | rel n, _, _, h => by
    cases h
    exact ⟨n, le_rfl⟩
  | select _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, h⟩ := h
    split_ifs at h with hc
    cases h
    exact exists_card_le_of_operators_subset' sch e (subset_of_insert_subset he) h₀
  | project _ _, he, _, _ => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | join e _, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨S₀, h₀, S₁, -, rfl⟩ := h
    obtain ⟨n, hn⟩ := exists_card_le_of_operators_subset' sch e
      (Finset.union_subset_iff.mp (subset_of_insert_subset he)).1 h₀
    exact ⟨n, hn.trans (Finset.card_le_card fun _ ha => Finset.mem_union_left _ ha)⟩
  | union e _, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, S₁, -, h⟩ := h
    split_ifs at h with hS
    cases h
    exact exists_card_le_of_operators_subset' sch e
      (Finset.union_subset_iff.mp (subset_of_insert_subset he)).1 h₀
  | diff _ _, he, _, _ => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | rename _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.map_eq_some_iff] at h
    obtain ⟨S₀, h₀, rfl⟩ := h
    obtain ⟨n, hn⟩ := exists_card_le_of_operators_subset' sch e (subset_of_insert_subset he) h₀
    exact ⟨n, hn.trans (Finset.card_map _).ge⟩

/-- Without renaming and difference, every attribute of the schema of a query is an attribute of
the schema of some base relation. -/
theorem exists_mem_of_operators_subset [DecidableEq A]
    (sch : N → Finset A) :
    ∀ e : Expr N A D,
      e.operators ⊆ {Operator.select, Operator.project, Operator.join, Operator.union} →
      ∀ {S : Finset A}, e.schema sch = some S → ∀ a ∈ S, ∃ n, a ∈ sch n
  | rel n, _, _, h => by
    cases h
    exact fun a ha => ⟨n, ha⟩
  | select _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, h⟩ := h
    split_ifs at h with hc
    cases h
    exact exists_mem_of_operators_subset sch e (subset_of_insert_subset he) h₀
  | project _ e, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, h⟩ := h
    split_ifs at h with hT
    cases h
    exact fun a ha =>
      exists_mem_of_operators_subset sch e (subset_of_insert_subset he) h₀ a (hT ha)
  | join e e', he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨S₀, h₀, S₁, h₁, rfl⟩ := h
    have he' := Finset.union_subset_iff.mp (subset_of_insert_subset he)
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact exists_mem_of_operators_subset sch e he'.1 h₀ a ha
    · exact exists_mem_of_operators_subset sch e' he'.2 h₁ a ha
  | union e _, he, _, h => by
    simp only [operators] at he
    simp only [schema, Option.bind_eq_some_iff] at h
    obtain ⟨S₀, h₀, S₁, -, h⟩ := h
    split_ifs at h with hS
    cases h
    exact exists_mem_of_operators_subset sch e
      (Finset.union_subset_iff.mp (subset_of_insert_subset he)).1 h₀
  | diff _ _, he, _, _ => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | rename _ _, he, _, _ => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)

/-- Without union and difference, a query has some base relation whose emptiness makes the value
of the query empty. -/
theorem exists_eval_eq_empty [DecidableEq A] [DecidableEq D] [Fintype A] :
    ∀ e : Expr N A D,
      e.operators ⊆ {Operator.select, Operator.project, Operator.join, Operator.rename} →
      ∃ n, ∀ db : N → Finset (Tuple A D), db n = ∅ → e.eval db = ∅
  | rel n, _ => ⟨n, fun _ h => h⟩
  | select _ e, he => by
    simp only [operators] at he
    obtain ⟨n, hn⟩ := exists_eval_eq_empty e (subset_of_insert_subset he)
    exact ⟨n, fun db h => by simp [eval, hn db h, Databases.select]⟩
  | project _ e, he => by
    simp only [operators] at he
    obtain ⟨n, hn⟩ := exists_eval_eq_empty e (subset_of_insert_subset he)
    exact ⟨n, fun db h => by simp [eval, hn db h, Databases.project]⟩
  | join e _, he => by
    simp only [operators] at he
    obtain ⟨n, hn⟩ :=
      exists_eval_eq_empty e (Finset.union_subset_iff.mp (subset_of_insert_subset he)).1
    exact ⟨n, fun db h => by simp [eval, hn db h, Databases.join]⟩
  | union _ _, he => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | diff _ _, he => by
    simp only [operators] at he
    exact absurd (he (Finset.mem_insert_self _ _)) (by decide)
  | rename _ e, he => by
    simp only [operators] at he
    obtain ⟨n, hn⟩ := exists_eval_eq_empty e (subset_of_insert_subset he)
    exact ⟨n, fun db h => by simp [eval, hn db h, Databases.rename]⟩

/-- **Join is not redundant.** With attributes `0, 1` and two base relations with schemas `{0}`
and `{1}`, the join of the two base relations is equivalent to no query over these attributes
and Boolean values that uses only selection, projection, union and renaming. Compare Abiteboul,
Hull and Vianu, *Foundations of Databases*, Exercise 4.29(b), p. 69; the witness is derived
here. -/
theorem join_not_redundant (e : Expr (Fin 2) (Fin 2) Bool)
    (he : e.operators ⊆ {Operator.select, Operator.project, Operator.union, Operator.rename}) :
    ¬ Equiv (fun n : Fin 2 => ({n} : Finset (Fin 2))) (join (rel 0) (rel 1)) e := by
  rintro ⟨S, h₀, he', -⟩
  obtain ⟨n, hn⟩ := exists_card_le_of_operators_subset _ e he he'
  have hS : S = {0, 1} := Option.some.inj (h₀.symm.trans (by decide))
  subst hS
  revert n
  decide

/-- **Projection is not redundant.** With attributes `0, 1` and one base relation with schema
`{0, 1}`, the projection of the base relation on `{0}` is equivalent to no query over these
attributes and Boolean values that uses only selection, join, union and renaming. Compare
Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 4.29(b), p. 69; the witness is
derived here. -/
theorem project_not_redundant (e : Expr (Fin 1) (Fin 2) Bool)
    (he : e.operators ⊆ {Operator.select, Operator.join, Operator.union, Operator.rename}) :
    ¬ Equiv (fun _ : Fin 1 => ({0, 1} : Finset (Fin 2))) (project {0} (rel 0)) e := by
  rintro ⟨S, h₀, he', -⟩
  obtain ⟨n, hn⟩ := exists_card_le_of_operators_subset' _ e he he'
  have hS : S = {0} := Option.some.inj (h₀.symm.trans (by decide))
  subst hS
  change ({0, 1} : Finset (Fin 2)).card ≤ ({0} : Finset (Fin 2)).card at hn
  exact absurd hn (by decide)

/-- **Renaming is not redundant.** With attributes `0, 1` and one base relation with schema
`{0}`, the renaming of the base relation along the swap of `0` and `1` is equivalent to no
query over these attributes and Boolean values that uses only selection, projection, join and
union. Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 4.29(b), p. 69;
the witness is derived here. -/
theorem rename_not_redundant (e : Expr (Fin 1) (Fin 2) Bool)
    (he : e.operators ⊆ {Operator.select, Operator.project, Operator.join, Operator.union}) :
    ¬ Equiv (fun _ : Fin 1 => ({0} : Finset (Fin 2)))
      (rename (_root_.Equiv.swap 0 1) (rel 0)) e := by
  rintro ⟨S, h₀, he', -⟩
  have hS : S = {1} := Option.some.inj (h₀.symm.trans (by decide))
  subst hS
  obtain ⟨n, hn⟩ := exists_mem_of_operators_subset _ e he he' 1 (by decide)
  change (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) at hn
  exact absurd hn (by decide)

/-- **Union is not redundant.** With one attribute, Boolean values and two base relations with
the same schema, the union of the two base relations is equivalent to no query over this
attribute and Boolean values that uses only selection, projection, join and renaming. Compare
Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 4.29(b), p. 69; the witness is
derived here. -/
theorem union_not_redundant (e : Expr (Fin 2) (Fin 1) Bool)
    (he : e.operators ⊆ {Operator.select, Operator.project, Operator.join, Operator.rename}) :
    ¬ Equiv (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1))) (union (rel 0) (rel 1)) e := by
  rintro ⟨-, -, -, heval⟩
  obtain ⟨n, hn⟩ := exists_eval_eq_empty e he
  let t : Tuple (Fin 1) Bool := fun _ => some true
  let db : Fin 2 → Finset (Tuple (Fin 1) Bool) := fun m => if m = n then ∅ else {t}
  have hdb : Conforms (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1))) db := by
    intro m u hu a
    by_cases hm : m = n
    · simp [db, hm] at hu
    · simp only [db, hm, ↓reduceIte, Finset.mem_singleton] at hu
      rw [hu]
      exact iff_of_true rfl (Finset.mem_univ a)
  have hmem : t ∈ (union (rel 0) (rel 1)).eval db := by
    simp only [eval, Finset.mem_union]
    by_cases h0 : (0 : Fin 2) = n
    · right
      simp [db, ← h0]
    · left
      simp [db, h0]
  rw [heval db hdb, hn db (by simp [db])] at hmem
  exact Finset.notMem_empty t hmem

end Expr

end Cslib.Databases
