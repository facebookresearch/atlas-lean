/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Parallel-correctness of conjunctive queries

A distribution policy sends each fact of a database to a set of workers. Each worker evaluates
the query on the facts it receives, and the evaluation is parallel-correct when the union of the
workers' answers is the centralized answer set. This file characterizes parallel-correctness of
a constant-free conjunctive query by its minimal valuations.

* `Policy W`: a distribution policy over the workers `W`, a set of workers for each fact.
* `localDB P D w`: the facts of `D` that `P` sends to the worker `w`.
* `required Q σ`: the facts that the assignment `σ` needs in order to satisfy the body of `Q`.
* `IsMinimal Q σ`: no assignment with the same head tuple needs a proper subset of these facts.
* `ParallelCorrect Q P`: on every database, `answers D Q` is the union over the workers `w` of
  `answers (localDB P D w) Q`.
* `parallelCorrect_iff_minimal_colocated`: `Q` is parallel-correct for `P` exactly when, for
  every minimal assignment, some worker receives every fact it needs.

Facts, databases, assignments and answers are those of `CSLibExt.Databases.ConjunctiveQueries`
and `CSLibExt.Databases.ConjunctiveQueriesConstants`: values are natural numbers, assignments
range over all of `ℕ`, and a database is a finite set of tuples for each relation name.

The characterization is condition (C1) of Lemma 3.4 of Ameloot, Geck, Ketsman, Neven and
Schwentick. Here the workers form an arbitrary type, possibly empty or infinite, no safety
condition is imposed on queries, and databases are those of `ConjunctiveQueries`; this setting is
derived here.

## References

* T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness and
  Transferability for Conjunctive Queries*, arXiv:1412.4030, §3 (Definitions 3.1–3.3 and
  Lemma 3.4).
-/

@[expose] public section

namespace Cslib.Databases.ParallelCorrectness

open Cslib.Databases.ConjunctiveQueries

/-- A fact `(r, t)`: the tuple `t` in the relation named `r`. Our own encoding, matching the
atoms `(relation, argument tuple)` of `CQ`. -/
abbrev Fact := ℕ × List ℕ

/-- A distribution policy over the workers `W`: for each fact, the set of workers that receive
it. A fact may go to no worker, to several, or to all of them. Our own encoding of the
distribution policies of Ameloot et al., §3. -/
abbrev Policy (W : Type*) := Fact → Set W

variable {W : Type*}

/-- The local database of the worker `w` under the policy `P`: the facts `(r, t)` of `D` with
`w ∈ P (r, t)`. Our own definition, following the local instances of Ameloot et al., §3. -/
noncomputable def localDB (P : Policy W) (D : DB) (w : W) : DB :=
  fun r => by classical exact (D r).filter fun t => w ∈ P (r, t)

/-- The facts that the assignment `σ` needs to satisfy the body of `Q`: one fact
`(r, ts.map σ)` for each body atom `(r, ts)` of `Q`. Our own definition, following the facts
required by a valuation in Ameloot et al., §3. -/
def required (Q : CQ) (σ : Assign) : Finset Fact :=
  (Q.body.map fun a => (a.1, a.2.map σ)).toFinset

/-- **Minimal assignment.** An assignment `σ` is minimal for `Q` when no assignment `τ` with the
same head tuple, `Q.head.map τ = Q.head.map σ`, needs a proper subset of the facts that `σ`
needs.

Our own definition, following Definition 3.3 (minimal valuations) of Ameloot, Geck, Ketsman,
Neven and Schwentick, *Parallel-Correctness and Transferability for Conjunctive Queries*,
arXiv:1412.4030, §3. Comparing valuations by their head tuple and their required facts is our
own reading. -/
def IsMinimal (Q : CQ) (σ : Assign) : Prop :=
  ∀ τ : Assign, Q.head.map τ = Q.head.map σ → ¬ required Q τ ⊂ required Q σ

/-- **Parallel-correctness on a database.** `Q` is parallel-correct on `D` for the policy `P`
when its answer set on `D` is the union, over all workers `w`, of its answer sets on the local
databases `localDB P D w`. Here `D` is any database of `ConjunctiveQueries` and `W` any type.

Our own definition, following Definition 3.1 of Ameloot, Geck, Ketsman, Neven and Schwentick,
*Parallel-Correctness and Transferability for Conjunctive Queries*, arXiv:1412.4030, §3. -/
def ParallelCorrectOn (Q : CQ) (P : Policy W) (D : DB) : Prop :=
  answers D Q = ⋃ w, answers (localDB P D w) Q

/-- **Parallel-correctness.** `Q` is parallel-correct for the policy `P` when it is
parallel-correct for `P` on every database of `ConjunctiveQueries`; `W` is any type.

Our own definition, following Definition 3.2 of Ameloot, Geck, Ketsman, Neven and Schwentick,
*Parallel-Correctness and Transferability for Conjunctive Queries*, arXiv:1412.4030, §3. -/
def ParallelCorrect (Q : CQ) (P : Policy W) : Prop :=
  ∀ D : DB, ParallelCorrectOn Q P D

/-- The database whose facts are exactly the facts of `F`. Our own definition. -/
def ofFacts (F : Finset Fact) : DB :=
  fun r => (F.filter fun f => f.1 = r).image Prod.snd

/-- `(r, t)` is a fact of `ofFacts F` exactly when it belongs to `F`. -/
theorem mem_ofFacts {F : Finset Fact} {r : ℕ} {t : List ℕ} : t ∈ ofFacts F r ↔ (r, t) ∈ F := by
  simp only [ofFacts, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, rfl⟩, rfl⟩
    exact hg
  · intro h
    exact ⟨(r, t), ⟨h, rfl⟩, rfl⟩

/-- `(r, t)` is a fact of the local database of `w` exactly when it is a fact of `D` sent to
`w` by `P`. -/
theorem mem_localDB {P : Policy W} {D : DB} {w : W} {r : ℕ} {t : List ℕ} :
    t ∈ localDB P D w r ↔ t ∈ D r ∧ w ∈ P (r, t) := by
  simp [localDB]

/-- A fact is needed by `σ` exactly when it instantiates a body atom of `Q` under `σ`. -/
theorem mem_required {Q : CQ} {σ : Assign} {f : Fact} :
    f ∈ required Q σ ↔ ∃ a ∈ Q.body, (a.1, a.2.map σ) = f := by
  simp [required]

/-- An assignment satisfies the body of `Q` in `D` exactly when every fact it needs is a fact
of `D`. -/
theorem satisfies_iff_required {D : DB} {Q : CQ} {σ : Assign} :
    Satisfies D Q σ ↔ ∀ f ∈ required Q σ, f.2 ∈ D f.1 := by
  constructor
  · intro h f hf
    obtain ⟨a, ha, rfl⟩ := mem_required.1 hf
    exact h a ha
  · intro h a ha
    exact h _ (mem_required.2 ⟨a, ha, rfl⟩)

/-- Every answer of `Q` on a local database is an answer of `Q` on the whole database: the
union of the local answers is always contained in the centralized answers. -/
theorem answers_localDB_subset (P : Policy W) (D : DB) (w : W) (Q : CQ) :
    answers (localDB P D w) Q ⊆ answers D Q := by
  rintro t ⟨σ, hσ, rfl⟩
  refine ⟨σ, satisfies_iff_required.2 fun f hf => ?_, rfl⟩
  exact (mem_localDB.1 (satisfies_iff_required.1 hσ f hf)).1

/-- Every assignment `σ` has a minimal assignment `τ` below it: `τ` has the same head tuple as
`σ` and needs a subset of the facts that `σ` needs. -/
theorem exists_isMinimal (Q : CQ) (σ : Assign) :
    ∃ τ : Assign, Q.head.map τ = Q.head.map σ ∧ required Q τ ⊆ required Q σ ∧
      IsMinimal Q τ := by
  suffices H : ∀ n, ∀ σ : Assign, (required Q σ).card = n →
      ∃ τ : Assign, Q.head.map τ = Q.head.map σ ∧ required Q τ ⊆ required Q σ ∧
        IsMinimal Q τ from H _ σ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ hσ
    by_cases hmin : IsMinimal Q σ
    · exact ⟨σ, rfl, subset_rfl, hmin⟩
    · simp only [IsMinimal, not_forall, not_not] at hmin
      obtain ⟨τ, hhead, hss⟩ := hmin
      obtain ⟨ρ, hρh, hρs, hρm⟩ := ih _ (hσ ▸ Finset.card_lt_card hss) τ rfl
      exact ⟨ρ, hρh.trans hhead, hρs.trans hss.subset, hρm⟩

/-- **Parallel-correctness through minimal assignments.** A constant-free conjunctive query `Q`
is parallel-correct for a distribution policy `P` over the workers `W` exactly when, for every
minimal assignment `σ` of `Q`, some worker `w` receives every fact that `σ` needs:
`∀ f ∈ required Q σ, w ∈ P f`. The workers form an arbitrary type, possibly empty or infinite.
Assignments range over all of `ℕ`, and no safety condition is imposed on `Q`.

Compare Ameloot, Geck, Ketsman, Neven and Schwentick, *Parallel-Correctness and Transferability
for Conjunctive Queries*, arXiv:1412.4030, §3, Lemma 3.4, condition (C1). The statement for an
arbitrary type of workers, for queries without a safety condition and for the databases of
`ConjunctiveQueries` is derived here. -/
theorem parallelCorrect_iff_minimal_colocated (Q : CQ) (P : Policy W) :
    ParallelCorrect Q P ↔
      ∀ σ : Assign, IsMinimal Q σ → ∃ w : W, ∀ f ∈ required Q σ, w ∈ P f := by
  constructor
  · intro hPC σ hmin
    have hans : Q.head.map σ ∈ answers (ofFacts (required Q σ)) Q :=
      ⟨σ, satisfies_iff_required.2 fun f hf => mem_ofFacts.2 hf, rfl⟩
    rw [hPC (ofFacts (required Q σ))] at hans
    obtain ⟨w, τ, hτ, hhead⟩ := Set.mem_iUnion.1 hans
    have hloc := satisfies_iff_required.1 hτ
    have hsub : required Q τ ⊆ required Q σ := fun f hf =>
      mem_ofFacts.1 (mem_localDB.1 (hloc f hf)).1
    have heq : required Q τ = required Q σ := by
      by_contra hne
      exact hmin τ hhead (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    refine ⟨w, fun f hf => ?_⟩
    rw [← heq] at hf
    exact (mem_localDB.1 (hloc f hf)).2
  · intro hC D
    apply Set.Subset.antisymm
    · rintro t ⟨σ, hσ, rfl⟩
      obtain ⟨τ, hhead, hsub, hmin⟩ := exists_isMinimal Q σ
      obtain ⟨w, hw⟩ := hC τ hmin
      refine Set.mem_iUnion.2 ⟨w, τ, satisfies_iff_required.2 fun f hf => ?_, hhead⟩
      exact mem_localDB.2 ⟨satisfies_iff_required.1 hσ f (hsub hf), hw f hf⟩
    · exact Set.iUnion_subset fun w => answers_localDB_subset P D w Q

end Cslib.Databases.ParallelCorrectness
