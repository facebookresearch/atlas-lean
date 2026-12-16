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

Facts are pairs `(r, t)` of a relation name and a tuple, as in the atoms of `CQ`. Facts,
databases, assignments and answers are those of `CSLibExt.Databases.ConjunctiveQueries` and
`CSLibExt.Databases.ConjunctiveQueriesConstants`: values are natural numbers, assignments range
over all of `ℕ`, and a database is a finite set of tuples for each relation name.

The characterization is condition (C1) of Lemma 3.4 of Ameloot, Geck, Ketsman, Neven and
Schwentick. Here the workers form an arbitrary type, possibly empty or infinite, no safety
condition is imposed on queries, and databases are those of `ConjunctiveQueries`; this setting is
derived here.

## References

* [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness and
  Transferability for Conjunctive Queries* (§2, Definitions 3.1–3.3 and
  Lemma 3.4)][ameloot2015parallel].
-/

@[expose] public section

namespace Cslib.Databases.ParallelCorrectness

open Cslib.Databases.ConjunctiveQueries

/-- **Distribution policy.** A distribution policy $P$ over a type $W$ of workers assigns to each
fact $R(\bar t)$, made of a relation name $R \in \mathbb{N}$ and a tuple $\bar t$ of natural
numbers, a set $P(R(\bar t)) \subseteq W$ of workers that receive it. A fact may go to no
worker, to several or to all of them. The type $W$ may be empty or infinite.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (§2, networks, data distribution and
policies)][ameloot2015parallel], for a nonempty finite set of nodes; an arbitrary type of workers
is allowed here. -/
abbrev Policy (W : Type*) := ℕ × List ℕ → Set W

variable {W : Type*}

/-- **Local database of a worker.** Let $P$ be a distribution policy over a type $W$ of workers,
$D$ a database, which gives a finite set $D(R)$ of tuples of natural numbers for each relation
name $R \in \mathbb{N}$, and $w \in W$ a worker. The local database $D_w$ of $w$ gives, for each
relation name $R$, the tuples $\bar t \in D(R)$ with $w \in P(R(\bar t))$: the facts of $D$ that
$P$ sends to $w$.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (§2, data chunks)][ameloot2015parallel]. -/
noncomputable def localDB (P : Policy W) (D : DB) (w : W) : DB :=
  fun r => by classical exact (D r).filter fun t => w ∈ P (r, t)

/-- **Facts required by an assignment.** Let $Q$ be a conjunctive query with body atoms
$R_1(\bar y_1), \dots, R_n(\bar y_n)$, whose relation names $R_i$ and variables are natural
numbers, and let $\sigma : \mathbb{N} \to \mathbb{N}$ be an assignment of values to variables.
The facts that $\sigma$ requires are $R_1(\sigma(\bar y_1)), \dots, R_n(\sigma(\bar y_n))$, where
$\sigma(\bar y)$ applies $\sigma$ to each entry of $\bar y$.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (§2, the facts a valuation
requires)][ameloot2015parallel]. -/
def required (Q : CQ) (σ : Assign) : Finset (ℕ × List ℕ) :=
  (Q.body.map fun a => (a.1, a.2.map σ)).toFinset

/-- **Minimal assignment.** Let $Q$ be a conjunctive query with head tuple $\bar x$ and let
$\sigma : \mathbb{N} \to \mathbb{N}$ be an assignment. Then $\sigma$ is minimal for $Q$ when no
assignment $\tau$ with $\tau(\bar x) = \sigma(\bar x)$ requires a proper subset of the facts
that $\sigma$ requires, the facts required by an assignment being the instances of the body
atoms of $Q$ under it.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (§2, the order between valuations, and
Definition 3.3)][ameloot2015parallel]. -/
def IsMinimal (Q : CQ) (σ : Assign) : Prop :=
  ∀ τ : Assign, Q.head.map τ = Q.head.map σ → ¬ required Q τ ⊂ required Q σ

/-- **Parallel-correctness on a database.** Let $Q$ be a conjunctive query with head tuple
$\bar x$, $P$ a distribution policy over a type $W$ of workers, possibly empty or infinite, and
$D$ a database. An assignment $\sigma$ of natural numbers to the variables gives an answer on
$D$ when every instantiated body atom $R(\sigma(\bar y))$ of $Q$ belongs to $D$; the answer is the
head tuple $\sigma(\bar x)$. Write $Q(D)$ for the set of answers of $Q$ on $D$, and $D_w$ for the
local database of a worker $w$, the facts of $D$ that $P$ sends to $w$. Then $Q$ is parallel-correct
on $D$ for $P$ when $Q(D) = \bigcup_{w \in W} Q(D_w)$.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (Definition 3.1)][ameloot2015parallel], for a
nonempty finite set of nodes; an arbitrary type of workers is allowed here. -/
def ParallelCorrectOn (Q : CQ) (P : Policy W) (D : DB) : Prop :=
  answers D Q = ⋃ w, answers (localDB P D w) Q

/-- **Parallel-correctness.** Let $Q$ be a constant-free conjunctive query with head tuple
$\bar x$. A policy $P$ sends each fact $f$ to a subset $P(f)$ of a worker type $W$, which may be
empty or infinite. An assignment $\sigma$ of natural numbers to the variables gives an answer on
a database $D$ when every instantiated body atom $R(\sigma(\bar y))$ of $Q$ belongs to $D$; the
answer is the head tuple $\sigma(\bar x)$, and $Q(D)$ is the set of these answers. Then $Q$ is
parallel-correct for $P$ when $Q(D) = \bigcup_{w \in W} Q(D_w)$ for every database $D$, where
$D_w$ is the set of facts of $D$ that $P$ sends to $w$.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (Definition 3.2)][ameloot2015parallel], for a
nonempty finite set of nodes; an arbitrary type of workers is allowed here. -/
def ParallelCorrect (Q : CQ) (P : Policy W) : Prop :=
  ∀ D : DB, ParallelCorrectOn Q P D

/-- **Database of a finite set of facts.** For a finite set $F$ of facts $R(\bar t)$, with
$R \in \mathbb{N}$ a relation name and $\bar t$ a tuple of natural numbers, this is the database
whose relation $R$ holds the tuples $\bar t$ with $R(\bar t) \in F$.

Source: derived here. -/
def ofFacts (F : Finset (ℕ × List ℕ)) : DB :=
  fun r => (F.filter fun f => f.1 = r).image Prod.snd

/-- **Facts of the database of a finite set of facts.** Let $F$ be a finite set of facts, $R$ a
relation name and $\bar t$ a tuple of natural numbers. Then $\bar t$ lies in the relation $R$ of
the database built from $F$ if and only if $R(\bar t) \in F$.

Source: derived here. -/
theorem mem_ofFacts {F : Finset (ℕ × List ℕ)} {r : ℕ} {t : List ℕ} :
    t ∈ ofFacts F r ↔ (r, t) ∈ F := by
  simp only [ofFacts, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, rfl⟩, rfl⟩
    exact hg
  · intro h
    exact ⟨(r, t), ⟨h, rfl⟩, rfl⟩

/-- **Facts of a local database.** Let $P$ be a distribution policy over a type $W$ of workers,
$D$ a database, $w \in W$ a worker, $R$ a relation name and $\bar t$ a tuple of natural numbers.
Then $\bar t$ lies in the relation $R$ of the local database of $w$ if and only if
$\bar t \in D(R)$ and $w \in P(R(\bar t))$.

Source: derived here. -/
theorem mem_localDB {P : Policy W} {D : DB} {w : W} {r : ℕ} {t : List ℕ} :
    t ∈ localDB P D w r ↔ t ∈ D r ∧ w ∈ P (r, t) := by
  simp [localDB]

/-- **Membership in the required facts.** Let $Q$ be a conjunctive query, $\sigma$ an assignment
of natural numbers to its variables and $f$ a fact. Then $\sigma$ requires $f$ if and only if
$f = R(\sigma(\bar y))$ for some body atom $R(\bar y)$ of $Q$.

Source: derived here. -/
theorem mem_required {Q : CQ} {σ : Assign} {f : ℕ × List ℕ} :
    f ∈ required Q σ ↔ ∃ a ∈ Q.body, (a.1, a.2.map σ) = f := by
  simp [required]

/-- **Satisfaction through required facts.** Let $D$ be a database, $Q$ a conjunctive query and
$\sigma$ an assignment. Then $\sigma(\bar y) \in D(R)$ for every body atom $R(\bar y)$ of $Q$ if
and only if $\bar t \in D(R)$ for every fact $R(\bar t)$ that $\sigma$ requires.

Source: derived here. -/
theorem satisfies_iff_required {D : DB} {Q : CQ} {σ : Assign} :
    Satisfies D Q σ ↔ ∀ f ∈ required Q σ, f.2 ∈ D f.1 := by
  constructor
  · intro h f hf
    obtain ⟨a, ha, rfl⟩ := mem_required.1 hf
    exact h a ha
  · intro h a ha
    exact h _ (mem_required.2 ⟨a, ha, rfl⟩)

/-- **Local answers are answers.** Let $P$ be a distribution policy over a type $W$ of workers,
$D$ a database, $w \in W$ a worker and $Q$ a conjunctive query with head tuple $\bar x$. Every
answer of $Q$ on the local database $D_w$, the facts of $D$ that $P$ sends to $w$, is an answer
of $Q$ on $D$. Here an assignment $\sigma$ of natural numbers to the variables gives an answer
on a database when every instantiated body atom $R(\sigma(\bar y))$ of $Q$ belongs to that
database, and the answer is the head tuple $\sigma(\bar x)$.

Source: derived here, from the monotonicity of conjunctive queries noted in [T. J. Ameloot,
G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness and Transferability for
Conjunctive Queries* (§2)][ameloot2015parallel]. -/
theorem answers_localDB_subset (P : Policy W) (D : DB) (w : W) (Q : CQ) :
    answers (localDB P D w) Q ⊆ answers D Q := by
  rintro t ⟨σ, hσ, rfl⟩
  refine ⟨σ, satisfies_iff_required.2 fun f hf => ?_, rfl⟩
  exact (mem_localDB.1 (satisfies_iff_required.1 hσ f hf)).1

/-- **Minimal assignments below an assignment.** Let $Q$ be a conjunctive query with head tuple
$\bar x$ and $\sigma$ an assignment of natural numbers to its variables. The facts that an
assignment requires are the body atoms $R(\bar y)$ of $Q$ instantiated by it, the facts
$R(\sigma(\bar y))$ for $\sigma$. There is an assignment $\tau$ with
$\tau(\bar x) = \sigma(\bar x)$ that requires only facts that $\sigma$ requires and is minimal:
no assignment $\rho$ with $\rho(\bar x) = \tau(\bar x)$ requires a proper subset of the facts that
$\tau$ requires.

Source: derived here, by induction on the number of required facts; the proof of Lemma 3.4 in
[T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness and
Transferability for Conjunctive Queries* (proof of Lemma 3.4)][ameloot2015parallel] uses this
step. -/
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

/-- **Parallel-correctness through minimal assignments.** Let $Q$ be a conjunctive query without
constants, $W$ a type of workers, possibly empty or infinite, and $P$ a distribution policy
sending each fact $f$ to a set $P(f) \subseteq W$. An assignment $\sigma$ maps variables to
natural numbers. It requires the facts $R(\sigma(\bar y))$ for the body atoms $R(\bar y)$ of $Q$,
and it is minimal when no assignment with the same head tuple requires a proper subset of these
facts. An answer on a database $D$ is a head tuple $\sigma(\bar x)$ from an assignment whose
instantiated body atoms all belong to $D$, where $\bar x$ is the head of $Q$. Then the answers of
$Q$ on every database $D$ are the union over $w \in W$ of its answers on the facts of $D$ that
$P$ sends to $w$ exactly when, for every minimal assignment $\sigma$, some worker $w$ lies in
$P(f)$ for every fact $f$ that $\sigma$ requires. For an assignment that requires no facts, the
condition still asks for a worker to exist. No safety condition is assumed.

Source: [T. J. Ameloot, G. Geck, B. Ketsman, F. Neven and T. Schwentick, *Parallel-Correctness
and Transferability for Conjunctive Queries* (Lemma 3.4, condition (C1))][ameloot2015parallel],
for a nonempty finite set of nodes and safe queries; the statement for any type of workers and
without safety is derived here. -/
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
