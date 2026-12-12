/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.SafeConjunctiveQueries

/-!
# Answers of a conjunctive query

`Cslib.Databases.ConjunctiveQueries.WithConstants.databaseActiveDomain` collects values
occurring in database facts.

## Main results

`Cslib.Databases.ConjunctiveQueries.WithConstants.mem_answers_iff_databaseActiveDomain`
characterizes answers of admissible queries by assignments and constant-fixing term maps
into that domain, and proves their length and entry membership.

## References

* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, preliminary version of 19 August 2022, Definition 12.1 and the semantics following
  Example 12.2 (pp. 93–94), and Theorem 13.2 (p. 102),
  <https://github.com/pdm-book/community>.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The active domain of the whole database: values occurring in any database fact. -/
def databaseActiveDomain (D : DB) : Set ℕ :=
  {x | ∃ r : ℕ, ∃ row ∈ D r, x ∈ row}

private theorem eval_mem_databaseActiveDomain (S : Schema) (Q : Query)
    (hQ : Q.Admissible S) (D : DB) (σ : Assign) (hσ : Satisfies D Q σ)
    (u : Term) (hu : u ∈ Q.head ++ Q.body.flatMap Prod.snd) :
    Term.eval σ u ∈ databaseActiveDomain D := by
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨a, ha, hua⟩ := hQ.head_mem_body u hu
    exact ⟨a.1, a.2.map (Term.eval σ), hσ a ha, List.mem_map.mpr ⟨u, hua, rfl⟩⟩
  · obtain ⟨a, ha, hua⟩ := List.mem_flatMap.mp hu
    exact ⟨a.1, a.2.map (Term.eval σ), hσ a ha, List.mem_map.mpr ⟨u, hua, rfl⟩⟩

/-- **Answers of a conjunctive query.** For an admissible query over a relational schema,
answers are precisely the head tuples of consistent assignments into the whole database's
active domain, equivalently of maps on its terms that fix constants and preserve body facts.
Every answer has the head's length and entries in that active domain.

Constants and variables use the disjoint constructors of `Term`, each indexed by `ℕ`.
`hQ` requires a nonempty, schema-typed body and a variable-only head whose variables occur in
the body. The query arity is `Q.head.length`; the existential assignment includes the body-only
variables. Repeated head variables retain their positions. For Boolean queries (`Q.head = []`),
truth means `[] ∈ answers D Q`, the instance `t = []` of the characterization below.
Assignments are restricted only on variables of the query; term maps are restricted only on
terms of the query. No finiteness assumption is made on the whole database's active domain.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, Definition 12.1 and the semantics following
Example 12.2 (pp. 93–94), and Theorem 13.2 (p. 102),
<https://github.com/pdm-book/community>. -/
public theorem mem_answers_iff_databaseActiveDomain
    (S : Schema) (Q : Query) (hQ : Q.Admissible S) (D : DB) (t : List ℕ) :
    (t ∈ answers D Q ↔
      ∃ σ : Assign, (∀ v ∈ Q.varOrder, σ v ∈ databaseActiveDomain D) ∧
        Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = t) ∧
    (t ∈ answers D Q ↔
      ∃ h : Term → ℕ,
        (∀ u ∈ Q.head ++ Q.body.flatMap Prod.snd, h u ∈ databaseActiveDomain D) ∧
        (∀ c ∈ Q.consts, h (.const c) = c) ∧
        (∀ a ∈ Q.body, a.2.map h ∈ D a.1) ∧ Q.head.map h = t) ∧
    (t ∈ answers D Q →
      t.length = Q.head.length ∧ ∀ x ∈ t, x ∈ databaseActiveDomain D)
    := by
  constructor
  · constructor
    · intro ht
      obtain ⟨σ, hσ, hhead⟩ := mem_answers.mp ht
      refine ⟨σ, ?_, hσ, hhead⟩
      intro v hv
      simp only [Query.varOrder, List.mem_dedup, List.mem_append, Query.headVars,
        Query.bodyVars, List.mem_flatMap] at hv
      rcases hv with ⟨u, hu, hv⟩ | ⟨a, ha, u, hu, hv⟩
      · cases u with
        | const c => simp [Term.vars] at hv
        | var w =>
          simp only [Term.vars, List.mem_singleton] at hv
          subst w
          exact eval_mem_databaseActiveDomain S Q hQ D σ hσ (.var v)
            (List.mem_append_left _ hu)
      · cases u with
        | const c => simp [Term.vars] at hv
        | var w =>
          simp only [Term.vars, List.mem_singleton] at hv
          subst w
          exact eval_mem_databaseActiveDomain S Q hQ D σ hσ (.var v)
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hu⟩))
    · rintro ⟨σ, _, hσ, hhead⟩
      exact mem_answers.mpr ⟨σ, hσ, hhead⟩
  · constructor
    · constructor
      · intro ht
        obtain ⟨σ, hσ, hhead⟩ := mem_answers.mp ht
        exact ⟨Term.eval σ, eval_mem_databaseActiveDomain S Q hQ D σ hσ,
          fun _ _ => rfl, hσ, hhead⟩
      · rintro ⟨h, _, hc, hbody, hhead⟩
        have heval (u : Term) (hu : u ∈ Q.head ++ Q.body.flatMap Prod.snd) :
            Term.eval (fun v => h (.var v)) u = h u := by
          cases u with
          | var v => rfl
          | const c =>
            apply (hc c ?_).symm
            rcases List.mem_append.mp hu with hu | hu
            · exact List.mem_append_left _
                (List.mem_flatMap.mpr ⟨.const c, hu, by simp [Term.consts]⟩)
            · obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp hu
              exact List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨a, ha, List.mem_flatMap.mpr ⟨.const c, hu, by simp [Term.consts]⟩⟩)
        refine mem_answers.mpr ⟨fun v => h (.var v), ?_, ?_⟩
        · intro a ha
          have heq := List.map_congr_left (fun u hu => heval u
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hu⟩)))
          rw [heq]
          exact hbody a ha
        · calc
            Q.head.map (Term.eval (fun v => h (.var v))) = Q.head.map h :=
              List.map_congr_left fun u hu => heval u (List.mem_append_left _ hu)
            _ = t := hhead
    · intro ht
      obtain ⟨σ, hσ, rfl⟩ := mem_answers.mp ht
      refine ⟨List.length_map .., ?_⟩
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact eval_mem_databaseActiveDomain S Q hQ D σ hσ u (List.mem_append_left _ hu)


end Cslib.Databases.ConjunctiveQueries.WithConstants
