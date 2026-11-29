/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sections
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Finite.Lattice

/-!
# Datalog: least fixpoint, minimum model and naive evaluation

A rule `R(u₀) ← R₁(u₁), …, Rₙ(uₙ)` is a head relation with a conjunctive query with constants
(`CSLibExt.Databases.ConjunctiveQueriesConstants`) whose head tuple is `u₀`; a program is a list
of rules; instances are sets of facts `(relation, tuple)`. Rules and programs are raw syntax:
arities are not enforced, so one relation name may occur with tuples of different lengths, and
safety (`Rule.Safe`) is a separate hypothesis. Fact sets are arbitrary: a relation name that
heads no rule of `P` is a *non-head relation* of `P`; on well-formed inputs over the schema of
`P` these are the extensional (EDB) relations of Abiteboul, Hull and Vianu.

`Program.groundWith P I` grounds every rule of `P` under every assignment and adds the fact
clause `f ←` for each `f ∈ I`, giving ground definite clauses
(`CSLibExt.Languages.LogicProgramming.LeastHerbrandModel`). Its immediate consequence operator
is `Program.immConseq P I` and its models are the models of `P` containing `I`
(`Program.immediateConsequence_groundWith`, `Program.isModel_groundWith_iff`), so the minimum
model, continuity and least fixpoint results below come from that library.

* `Program.lfp_immConseq_eq_minModel`, `Program.lfp_immConseq_eq_iSup_iterate`: the least
  fixpoint of `Program.immConseq P I`, that is `K ↦ I ∪ Program.conseq P K`, is the minimum
  model of `P` containing `I` and the union of the naive iterates from `I`.
  Since the operator bakes in `I`, the `OrderHom.lfp` and Kleene iteration theorems need no
  hypothesis on the relations of `I`.
* `Program.isLeast_minModel_fixedPoints_T`, `Program.minModel_eq_iSup_iterate_T`:
  for an input `I` whose facts are all over non-head relations of `P`, `P.minModel I` is the
  least fixpoint of the operator `Program.T P` containing `I`, and the union of its iterates
  from `I`. `Program.T P` extends the operator `T_P` of Abiteboul, Hull and Vianu to arbitrary
  fact sets and agrees with it on well-formed instances over the schema of `P`.
* `Program.iterate_immConseq_eq_lfp`: for a safe program, a finite input `I` and a list `A`
  containing every entry of every tuple of `I` and every constant of every rule of `P`, naive
  iteration from `I` stops within `(Program.possibleIDB P A).card` steps.
* `Program.conseq_iUnion_possibleIDB_subset`, `Program.isModel_iUnion_possibleIDB`: for a
  safe program, a finite input `I` and a list `A` containing every entry of every tuple of
  `I` and every constant of every rule of `P`, consequences on the bounded construction
  `↑I ∪ ↑(P.possibleIDB A)` stay inside it, so the bounded construction is a model of `P`.
* `Program.minModel_subset_iUnion_possibleIDB`: under the same hypotheses, `P.minModel ↑I`
  contains `↑I` and is contained in the bounded construction; the corollaries
  `Program.tuple_mem_of_mem_minModel` and `Program.isIDB_of_mem_minModel_of_not_mem` say
  its facts draw their tuple entries from `A` and its non-input facts are intensional.
* `Program.mem_possibleIDB`, `Program.mem_possibleIDB_iff`,
  `Program.isIDB_of_mem_possibleIDB`, `Program.edb_mem_of_mem_iUnion_possibleIDB`: possible
  intensional facts draw their tuple entries from `A` and sit over head relations of `P`,
  so the non-head part of the bounded construction is `I`.
* `Rule.conseq_ofDB`: on a database, the consequences of a rule are the answers of its query.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Section 12.3 (Lemma 12.3.1, Theorems 12.3.2 and 12.3.4, Remark 12.3.5).
* M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
  Data*, Chapter 35.
-/

@[expose] public section

namespace Cslib.Databases.Datalog

open Cslib.Databases.ConjunctiveQueries (DB Assign)
open Cslib.Databases.ConjunctiveQueries.WithConstants
open OmegaCompletePartialOrder

/-- A fact: a relation name together with a tuple of domain elements. Relation names and domain
elements are natural numbers. -/
abbrev Fact := ℕ × List ℕ

/-- A Datalog rule `R(u₀) ← R₁(u₁), …, Rₙ(uₙ)`: the head relation `rel` (here `R`) and a
conjunctive query with constants `query`, whose head tuple is the argument tuple `u₀` of the
head atom and whose body atoms are the body atoms of the rule. Terms are variables and
constants; there are no function symbols. This is raw syntax: arities are not enforced (one
relation name may occur with tuples of different lengths, as in `H(x) ← E(x), E(x, x)`), and
safety is the separate predicate `Rule.Safe`. -/
structure Rule where
  /-- The relation name of the head atom. -/
  rel : ℕ
  /-- The head tuple and the body atoms, as a conjunctive query with constants. -/
  query : Query

/-- A Datalog program: a finite list of rules, as raw syntax (see `Rule`). No schema is
recorded: the relations of a program are not declared, so the empty program has no head
relation and `Program.T []` keeps every fact. -/
abbrev Program := List Rule

/-- A rule is safe (range restricted) when every variable of its head tuple occurs in some body
atom. Safety is a separate hypothesis, not part of `Rule`; only the stabilization results
(`Program.lfp_immConseq_subset`, `Program.iterate_immConseq_eq_lfp`) assume it. -/
def Rule.Safe (R : Rule) : Prop :=
  ∀ v : ℕ, Term.var v ∈ R.query.head → ∃ a ∈ R.query.body, Term.var v ∈ a.2

/-- A program is safe when each of its rules is safe. -/
def Program.Safe (P : Program) : Prop :=
  ∀ R ∈ P, R.Safe

/-- The body of a conjunctive query with constants `Q` holds in a set of facts `K` under an
assignment `σ` when every body atom `(r, ts)`, with its terms evaluated by `σ` (constants
fixed), gives a fact `(r, ts.map (Term.eval σ))` of `K`. Assignments range over all of `ℕ`. -/
def BodyHolds (K : Set Fact) (Q : Query) (σ : Assign) : Prop :=
  ∀ a ∈ Q.body, (a.1, a.2.map (Term.eval σ)) ∈ K

/-- The immediate consequences of a rule `R` on a set of facts `K`: the head facts
`(R.rel, R.query.head.map (Term.eval σ))` of the assignments `σ`, ranging over all of `ℕ`,
under which the body of `R` holds in `K`. -/
def Rule.conseq (R : Rule) (K : Set Fact) : Set Fact :=
  {f | ∃ σ : Assign, BodyHolds K R.query σ ∧ (R.rel, R.query.head.map (Term.eval σ)) = f}

/-- The immediate consequences of a program `P` on a set of facts `K`: the union over the rules
`R` of `P` of the immediate consequences of `R` on `K`. -/
def Program.conseq (P : Program) (K : Set Fact) : Set Fact :=
  {f | ∃ R ∈ P, f ∈ R.conseq K}

/-- A set of facts `K` is a model of a program `P` when it satisfies every rule of `P`: for each
rule `R` of `P` and each assignment `σ` under which the body of `R` holds in `K`, the head fact
`(R.rel, R.query.head.map (Term.eval σ))` is in `K`. -/
def Program.IsModel (P : Program) (K : Set Fact) : Prop :=
  ∀ R ∈ P, ∀ σ : Assign, BodyHolds K R.query σ → (R.rel, R.query.head.map (Term.eval σ)) ∈ K

/-- The minimum model of a program `P` containing a set of facts `I`, written `P(I)`: the
intersection of all models of `P` that contain `I`. -/
def Program.minModel (P : Program) (I : Set Fact) : Set Fact :=
  ⋂₀ {K | I ⊆ K ∧ P.IsModel K}

/-- A relation name `r` is intensional (IDB) for a program `P` when it is the head relation of
some rule of `P`. Every other relation name is a non-head relation of `P`; on well-formed inputs
over the schema of `P` these are the extensional (EDB) relations, but a fact set may mention
non-head relations that the textbook schema of `P` does not contain. -/
def Program.IsIDB (P : Program) (r : ℕ) : Prop :=
  ∃ R ∈ P, R.rel = r

/-- Immediate consequences are monotone: if `K ⊆ L` then `P.conseq K ⊆ P.conseq L`. -/
theorem Program.conseq_mono (P : Program) : Monotone P.conseq := by
  rintro K L hKL f ⟨R, hR, σ, hb, rfl⟩
  exact ⟨R, hR, σ, fun a ha => hKL (hb a ha), rfl⟩

/-- The immediate consequence operator `T_P` of a program `P` (Abiteboul, Hull and Vianu,
Section 12.3), extended to arbitrary fact sets: `T_P(K)` consists of the facts of `K` over
non-head relations of `P` together with the immediate consequences `P.conseq K` of the rules of
`P` on `K`. On well-formed instances over the schema of `P` it agrees with the textbook
operator, which is defined only there. The companion operator `Program.immConseq P I` below
keeps all of `I` instead of only its non-head part; the two agree on iterates from an input over
non-head relations (`Program.iterate_T_eq_iterate_immConseq`). -/
def Program.T (P : Program) : Set Fact →o Set Fact where
  toFun K := {f | f ∈ K ∧ ¬ P.IsIDB f.1} ∪ P.conseq K
  monotone' _ _ hKL :=
    Set.union_subset_union (fun _ hf => ⟨hKL hf.1, hf.2⟩) (P.conseq_mono hKL)

/-- The operator of a program `P` with input `I`: `K ↦ I ∪ P.conseq K`, the facts of `I`
together with the immediate consequences of the rules of `P` on `K`. Baking in `I` is what lets
the `OrderHom.lfp` and Kleene iteration theorems apply with no hypothesis on the relations of
`I`, unlike `Program.T P` above. -/
def Program.immConseq (P : Program) (I : Set Fact) : Set Fact →o Set Fact where
  toFun K := I ∪ P.conseq K
  monotone' _ _ hKL := Set.union_subset_union_right I (P.conseq_mono hKL)

/-- The ground instance of a rule `R` under an assignment `σ`, as a ground definite clause over
facts: its head is the head fact `(R.rel, R.query.head.map (Term.eval σ))` and its body lists
the facts `(a.1, a.2.map (Term.eval σ))` of the body atoms `a` of `R`. -/
def Rule.ground (R : Rule) (σ : Assign) : LogicProgramming.DefiniteClause Fact :=
  ⟨(R.rel, R.query.head.map (Term.eval σ)),
    R.query.body.map fun a => (a.1, a.2.map (Term.eval σ))⟩

/-- The ground instances of the rules of a program `P` under all assignments. -/
def Program.ground (P : Program) : Set (LogicProgramming.DefiniteClause Fact) :=
  {c | ∃ R ∈ P, ∃ σ : Assign, R.ground σ = c}

/-- The ground instances of the rules of `P`, together with the fact clause `f ←` (empty body)
for each fact `f` of `I`. -/
def Program.groundWith (P : Program) (I : Set Fact) :
    Set (LogicProgramming.DefiniteClause Fact) :=
  P.ground ∪ (fun f => (⟨f, []⟩ : LogicProgramming.DefiniteClause Fact)) '' I

/-- The body of a rule holds in `K` under `σ` exactly when every body fact of its ground
instance under `σ` is in `K`. -/
private theorem bodyHolds_iff_ground (K : Set Fact) (R : Rule) (σ : Assign) :
    BodyHolds K R.query σ ↔ ∀ b ∈ (R.ground σ).body, b ∈ K := by
  simp only [BodyHolds, Rule.ground, List.forall_mem_map]

/-- The immediate consequence operator of the ground instances of `P` is `P.conseq`. No safety
or finiteness hypothesis is needed. -/
theorem Program.immediateConsequence_ground (P : Program) (K : Set Fact) :
    LogicProgramming.immediateConsequence P.ground K = P.conseq K := by
  ext f
  constructor
  · rintro ⟨_, ⟨R, hR, σ, rfl⟩, rfl, hb⟩
    exact ⟨R, hR, σ, (bodyHolds_iff_ground K R σ).mpr hb, rfl⟩
  · rintro ⟨R, hR, σ, hb, rfl⟩
    exact ⟨R.ground σ, ⟨R, hR, σ, rfl⟩, rfl, (bodyHolds_iff_ground K R σ).mp hb⟩

/-- The immediate consequence operator of `P.groundWith I` is `P.immConseq I`, on every
argument. No safety or finiteness hypothesis is needed. -/
theorem Program.immediateConsequence_groundWith (P : Program) (I : Set Fact) :
    LogicProgramming.immediateConsequence (P.groundWith I) = P.immConseq I := by
  refine DFunLike.ext _ _ fun K => ?_
  change LogicProgramming.immediateConsequence (P.groundWith I) K = I ∪ P.conseq K
  rw [← P.immediateConsequence_ground K]
  ext f
  constructor
  · rintro ⟨c, hc | ⟨g, hg, rfl⟩, rfl, hb⟩
    · exact Set.mem_union_right _ ⟨c, hc, rfl, hb⟩
    · exact Set.mem_union_left _ hg
  · rintro (hf | ⟨c, hc, rfl, hb⟩)
    · exact ⟨⟨f, []⟩, Set.mem_union_right _ ⟨f, hf, rfl⟩, rfl,
        fun b hb => absurd hb List.not_mem_nil⟩
    · exact ⟨c, Set.mem_union_left _ hc, rfl, hb⟩

/-- The Herbrand models of the ground instances of `P` are exactly the models of `P`. -/
theorem Program.isModel_ground_iff (P : Program) (K : Set Fact) :
    LogicProgramming.IsModel P.ground K ↔ P.IsModel K := by
  constructor
  · intro h R hR σ hb
    exact h (R.ground σ) ⟨R, hR, σ, rfl⟩ ((bodyHolds_iff_ground K R σ).mp hb)
  · rintro h _ ⟨R, hR, σ, rfl⟩ hb
    exact h R hR σ ((bodyHolds_iff_ground K R σ).mpr hb)

/-- The Herbrand models of `P.groundWith I` are exactly the models of `P` containing `I`. No
safety or finiteness hypothesis is needed. -/
theorem Program.isModel_groundWith_iff (P : Program) (I K : Set Fact) :
    LogicProgramming.IsModel (P.groundWith I) K ↔ I ⊆ K ∧ P.IsModel K := by
  rw [← P.isModel_ground_iff]
  constructor
  · intro h
    refine ⟨fun f hf => h ⟨f, []⟩ (Set.mem_union_right _ ⟨f, hf, rfl⟩) ?_,
      fun c hc => h c (Set.mem_union_left _ hc)⟩
    intro b hb
    exact absurd hb List.not_mem_nil
  · rintro ⟨hIK, hK⟩ c (hc | ⟨f, hf, rfl⟩) hb
    · exact hK c hc hb
    · exact hIK hf

/-- The models of `P` containing `I` are the Herbrand models of `P.groundWith I`. -/
private theorem setOf_isModel_groundWith (P : Program) (I : Set Fact) :
    {K | I ⊆ K ∧ P.IsModel K} = {K | LogicProgramming.IsModel (P.groundWith I) K} :=
  Set.ext fun K => (P.isModel_groundWith_iff I K).symm

/-- The minimum model of `P` containing `I` is the least Herbrand model of `P.groundWith I`. -/
theorem Program.minModel_eq_leastModel (P : Program) (I : Set Fact) :
    P.minModel I = LogicProgramming.leastModel (P.groundWith I) := by
  rw [Program.minModel, setOf_isModel_groundWith, LogicProgramming.leastModel]

/-- A set of facts `K` is a model of a program `P` exactly when `P.conseq K ⊆ K`. -/
theorem Program.isModel_iff_conseq_subset (P : Program) (K : Set Fact) :
    P.IsModel K ↔ P.conseq K ⊆ K := by
  rw [← P.isModel_ground_iff, LogicProgramming.isModel_iff_immediateConsequence_subset,
    P.immediateConsequence_ground]

/-- **Models are the pre-fixed points of `T_P`** (Abiteboul, Hull and Vianu, Lemma 12.3.1(ii)).
A set of facts `K` is a model of a program `P` exactly when `P.T K ⊆ K`. -/
theorem Program.isModel_iff_T_subset (P : Program) (K : Set Fact) :
    P.IsModel K ↔ P.T K ⊆ K := by
  rw [Program.isModel_iff_conseq_subset]
  constructor
  · intro h
    change ({f | f ∈ K ∧ ¬ P.IsIDB f.1} ∪ P.conseq K) ⊆ K
    rw [Set.union_subset_iff]
    exact ⟨fun _ hf => hf.1, h⟩
  · intro h f hf
    apply h
    exact Set.mem_union_right _ hf

/-- **Minimum model.** For every program `P` and set of facts `I`, `P.minModel I` is the least
set of facts that contains `I` and is a model of `P`. -/
theorem Program.isLeast_minModel (P : Program) (I : Set Fact) :
    IsLeast {K | I ⊆ K ∧ P.IsModel K} (P.minModel I) := by
  rw [setOf_isModel_groundWith, P.minModel_eq_leastModel]
  exact (LogicProgramming.leastModel_characterization (P.groundWith I)).2.1

/-- **The operator with input is ω-continuous.** For every program `P` and set of facts `I`, the
operator `P.immConseq I` is `ωScottContinuous`: it preserves suprema of increasing chains of
sets of facts. No safety or finiteness hypothesis is needed. -/
theorem Program.ωScottContinuous_immConseq (P : Program) (I : Set Fact) :
    ωScottContinuous (P.immConseq I) := by
  rw [← P.immediateConsequence_groundWith I]
  exact LogicProgramming.ωScottContinuous_immediateConsequence _

/-- **Least fixpoint equals minimum model.** For every program `P` and set of facts `I`, the
least fixpoint of `P.immConseq I` is the minimum model `P.minModel I` of `P` containing `I`. No
safety or finiteness hypothesis is needed. -/
theorem Program.lfp_immConseq_eq_minModel (P : Program) (I : Set Fact) :
    (P.immConseq I).lfp = P.minModel I := by
  rw [← P.immediateConsequence_groundWith I, P.minModel_eq_leastModel]
  exact (LogicProgramming.leastModel_characterization (P.groundWith I)).2.2.1.symm

/-- **Least fixpoint equals the naive iteration limit.** For every program `P` and set of facts
`I`, the least fixpoint of `P.immConseq I` is the union over `n` of the iterates
`(P.immConseq I)^[n] I` of the operator starting from `I`. No safety or finiteness hypothesis
is needed. -/
theorem Program.lfp_immConseq_eq_iSup_iterate (P : Program) (I : Set Fact) :
    (P.immConseq I).lfp = ⨆ n, (P.immConseq I)^[n] I := by
  rw [fixedPoints.lfp_eq_sSup_iterate _ (P.ωScottContinuous_immConseq I)]
  apply le_antisymm
  · apply iSup_le
    intro n
    apply le_iSup_of_le n
    exact ((P.immConseq I).monotone.iterate n) bot_le
  · apply iSup_le
    intro n
    apply le_iSup_of_le (n + 1)
    change (P.immConseq I)^[n] I ≤ (P.immConseq I)^[n] ((P.immConseq I) ⊥)
    exact ((P.immConseq I).monotone.iterate n) Set.subset_union_left

/-- Every iterate of the operator with input `I` from `I` contains `I`. -/
private theorem subset_iterate_immConseq (P : Program) (I : Set Fact) (n : ℕ) :
    I ⊆ (P.immConseq I)^[n] I := by
  induction n with
  | zero =>
    intro f hf
    exact hf
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact Set.subset_union_left

/-- Every fact over a non-head relation of `P` in an iterate of the operator with input `I` from
`I` is in `I`: a consequence of a rule is over the head relation of that rule. -/
private theorem edb_mem_of_mem_iterate_immConseq (P : Program) (I : Set Fact) (n : ℕ)
    (e : Fact) (he : e ∈ (P.immConseq I)^[n] I) (hEDB : ¬ P.IsIDB e.1) : e ∈ I := by
  induction n generalizing e with
  | zero =>
    exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at he
    obtain heI | ⟨R, hR, σ, hb, heq⟩ := he
    · exact heI
    · subst heq
      exact absurd ⟨R, hR, rfl⟩ hEDB

/-- **`T_P` and the operator with input agree from an input over non-head relations.** Let `P`
be a program and `I` a set of facts none of whose relations heads a rule of `P` (on a
well-formed input over the schema of `P`: an instance over its EDB relations). Then for every
`n`, the `n`-th iterate of `T_P` from `I` equals the `n`-th iterate of `P.immConseq I` from
`I`. -/
theorem Program.iterate_T_eq_iterate_immConseq (P : Program) {I : Set Fact}
    (hI : ∀ f ∈ I, ¬ P.IsIDB f.1) (n : ℕ) :
    P.T^[n] I = (P.immConseq I)^[n] I := by
  have hTeq : ∀ n, P.T ((P.immConseq I)^[n] I) =
      (P.immConseq I) ((P.immConseq I)^[n] I) := by
    intro n
    change ({f | f ∈ (P.immConseq I)^[n] I ∧ ¬ P.IsIDB f.1} ∪
        P.conseq ((P.immConseq I)^[n] I) = I ∪ P.conseq ((P.immConseq I)^[n] I))
    congr 1
    ext e
    constructor
    · rintro ⟨heJ, heEDB⟩
      exact edb_mem_of_mem_iterate_immConseq P I n e heJ heEDB
    · intro heI
      exact ⟨subset_iterate_immConseq P I n heI, hI e heI⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hTeq n

/-- The input is contained in the least fixpoint of the operator with input `I`. -/
private theorem subset_lfp_immConseq (P : Program) (I : Set Fact) :
    I ⊆ (P.immConseq I).lfp := by
  rw [← (P.immConseq I).map_lfp]
  exact Set.subset_union_left

/-- Every fact over a non-head relation of `P` in the least fixpoint of the operator with input
`I` is in `I`. -/
private theorem edb_mem_of_mem_lfp_immConseq (P : Program) (I : Set Fact)
    (e : Fact) (he : e ∈ (P.immConseq I).lfp) (hEDB : ¬ P.IsIDB e.1) : e ∈ I := by
  rw [P.lfp_immConseq_eq_iSup_iterate, Set.iSup_eq_iUnion, Set.mem_iUnion] at he
  obtain ⟨n, hn⟩ := he
  exact edb_mem_of_mem_iterate_immConseq P I n e hn hEDB

/-- **Minimum fixpoint of `T_P` containing the input** (Abiteboul, Hull and Vianu,
Theorem 12.3.2). Let `P` be a program and `I` a set of facts none of whose relations heads a
rule of `P`. Then `P.minModel I` is the least set of facts `K` with `I ⊆ K` and `P.T K = K`. -/
theorem Program.isLeast_minModel_fixedPoints_T (P : Program) {I : Set Fact}
    (hI : ∀ f ∈ I, ¬ P.IsIDB f.1) :
    IsLeast {K | I ⊆ K ∧ P.T K = K} (P.minModel I) := by
  have hlfp : (P.immConseq I).lfp = P.minModel I := P.lfp_immConseq_eq_minModel I
  have hTfix : P.T (P.minModel I) = P.minModel I := by
    rw [← hlfp]
    have hEDB : {f | f ∈ (P.immConseq I).lfp ∧ ¬ P.IsIDB f.1} = I := by
      ext e
      constructor
      · rintro ⟨he, hne⟩
        exact edb_mem_of_mem_lfp_immConseq P I e he hne
      · intro heI
        exact ⟨subset_lfp_immConseq P I heI, hI e heI⟩
    change ({f | f ∈ (P.immConseq I).lfp ∧ ¬ P.IsIDB f.1} ∪
        P.conseq ((P.immConseq I).lfp) = (P.immConseq I).lfp)
    rw [hEDB]
    exact (P.immConseq I).map_lfp
  constructor
  · exact ⟨(P.isLeast_minModel I).1.1, hTfix⟩
  · intro K hK
    obtain ⟨hIK, hTK⟩ := hK
    have hmodel : P.IsModel K := (P.isModel_iff_T_subset K).mpr (le_of_eq hTK)
    exact (P.isLeast_minModel I).2 ⟨hIK, hmodel⟩

/-- **Naive evaluation computes the minimum model** (Abiteboul, Hull and Vianu,
Theorem 12.3.4). Let `P` be a program and `I` a set of facts none of whose relations heads a
rule of `P`. Then `P.minModel I` is the union over `n` of the iterates `P.T^[n] I` of `T_P`
starting from `I`. -/
theorem Program.minModel_eq_iSup_iterate_T (P : Program) {I : Set Fact}
    (hI : ∀ f ∈ I, ¬ P.IsIDB f.1) :
    P.minModel I = ⨆ n, P.T^[n] I := by
  rw [← P.lfp_immConseq_eq_minModel, P.lfp_immConseq_eq_iSup_iterate]
  exact iSup_congr fun n => (P.iterate_T_eq_iterate_immConseq hI n).symm

/-- The tuples of length `k` with every entry in the list `A`. -/
def tuples (A : List ℕ) (k : ℕ) : List (List ℕ) :=
  (List.replicate k A).sections

/-- The possible intensional facts of a program `P` over the domain elements in the list `A`:
the facts `(R.rel, t)` for a rule `R` of `P` and a tuple `t` with entries in `A` whose length is
the length of the head tuple of `R`. -/
def Program.possibleIDB (P : Program) (A : List ℕ) : Finset Fact :=
  (P.flatMap fun R => (tuples A R.query.head.length).map fun t => (R.rel, t)).toFinset

/-- Every entry of a section over lists whose entries are all in `A` is in `A`. -/
private theorem mem_of_mem_sections (A : List ℕ) (t : List ℕ) (L : List (List ℕ))
    (hL : ∀ B ∈ L, ∀ c ∈ B, c ∈ A) (ht : List.Forall₂ (· ∈ ·) t L) (c : ℕ) (hc : c ∈ t) :
    c ∈ A := by
  revert hL hc
  induction ht with
  | nil =>
    intro hL hc
    exact absurd hc List.not_mem_nil
  | cons hmem _ ih =>
    intro hL hc
    rw [List.mem_cons] at hc
    obtain rfl | hc' := hc
    · exact hL _ (List.mem_cons.mpr (Or.inl rfl)) _ hmem
    · exact ih (fun B hB c' hc' => hL B (List.mem_cons.mpr (Or.inr hB)) c' hc') hc'

/-- Every entry of the tuple of a possible intensional fact is in `A`. -/
private theorem mem_of_mem_possibleIDB_tuple (P : Program) (A : List ℕ) (f : Fact)
    (hf : f ∈ P.possibleIDB A) : ∀ c ∈ f.2, c ∈ A := by
  unfold Program.possibleIDB at hf
  rw [List.mem_toFinset, List.mem_flatMap] at hf
  obtain ⟨R, hR, hmap⟩ := hf
  rw [List.mem_map] at hmap
  obtain ⟨t, ht, hft⟩ := hmap
  subst hft
  intro c hc
  unfold tuples at ht
  exact mem_of_mem_sections A t (List.replicate R.query.head.length A)
    (fun B hB c' hc' => by
      obtain rfl := List.eq_of_mem_replicate hB
      exact hc')
    (List.mem_sections.mp ht) c hc

/-- A tuple of length `k` with every entry in `A` is a tuple over `A`. -/
private theorem mem_tuples_of_forall_mem (A : List ℕ) (k : ℕ) (t : List ℕ)
    (hlen : t.length = k) (hmem : ∀ c ∈ t, c ∈ A) : t ∈ tuples A k := by
  unfold tuples
  rw [List.mem_sections]
  revert hlen hmem
  induction t generalizing k with
  | nil =>
    intro hlen hmem
    obtain rfl : k = 0 := by simpa using hlen.symm
    rw [List.replicate_zero]
    exact List.Forall₂.nil
  | cons x xs ih =>
    intro hlen hmem
    have hk : k = xs.length + 1 := by
      have hlen' : xs.length + 1 = k := by simpa using hlen
      omega
    subst hk
    rw [List.replicate_succ]
    refine List.Forall₂.cons (hmem x (List.mem_cons.mpr (Or.inl rfl))) ?_
    exact ih _ rfl (fun c hc => hmem c (List.mem_cons.mpr (Or.inr hc)))

/-- Every head term of a safe rule whose body holds in `I ∪ P.possibleIDB A` evaluates into
`A`: constants occur in the rule, so `hA` applies; variables occur in some body atom by
safety, and that atom's fact lies in `I` (covered by `hI`) or in `P.possibleIDB A`. -/
private theorem eval_head_mem (P : Program) (hP : P.Safe) (I : Finset Fact) (A : List ℕ)
    (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A)
    (R : Rule) (hR : R ∈ P) (σ : Assign)
    (hb : BodyHolds (↑I ∪ ↑(P.possibleIDB A)) R.query σ)
    (t : Term) (ht : t ∈ R.query.head) : Term.eval σ t ∈ A := by
  cases t with
  | const c =>
    change c ∈ A
    apply hA R hR
    exact List.mem_append_left _
      (List.mem_flatMap.mpr ⟨Term.const c, ht, List.mem_singleton.mpr rfl⟩)
  | var v =>
    obtain ⟨a, ha, hmem⟩ := hP R hR v ht
    have hfact := hb a ha
    have hσmem : σ v ∈ (a.1, a.2.map (Term.eval σ)).2 :=
      List.mem_map.mpr ⟨Term.var v, hmem, rfl⟩
    obtain hInI | hInP := hfact
    · rw [Finset.mem_coe] at hInI
      exact hI _ hInI _ hσmem
    · rw [Finset.mem_coe] at hInP
      exact mem_of_mem_possibleIDB_tuple P A _ hInP _ hσmem

/-- **Derived facts are possible intensional facts.** Let `P` be a safe program, `I` a finite
set of facts and `A` a list of domain elements containing every entry of every tuple of `I` and
every constant of every rule of `P`. Then the least fixpoint of `P.immConseq I` is contained in
`I ∪ P.possibleIDB A`. -/
theorem Program.lfp_immConseq_subset (P : Program) (hP : P.Safe) (I : Finset Fact) (A : List ℕ)
    (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) :
    (P.immConseq ↑I).lfp ⊆ ↑I ∪ ↑(P.possibleIDB A) := by
  apply OrderHom.lfp_le
  change (↑I ∪ P.conseq (↑I ∪ ↑(P.possibleIDB A))) ⊆ ↑I ∪ ↑(P.possibleIDB A)
  rw [Set.union_subset_iff]
  refine ⟨Set.subset_union_left, ?_⟩
  rintro f ⟨R, hR, σ, hb, rfl⟩
  refine Set.mem_union_right _ ?_
  rw [Finset.mem_coe]
  unfold Program.possibleIDB
  rw [List.mem_toFinset, List.mem_flatMap]
  refine ⟨R, hR, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  apply mem_tuples_of_forall_mem
  · exact List.length_map (Term.eval σ)
  · intro c hc
    rw [List.mem_map] at hc
    obtain ⟨t, ht, hct⟩ := hc
    rw [← hct]
    exact eval_head_mem P hP I A hI hA R hR σ hb t ht

/-- **Consequences stay in the bounded construction.** Let `P` be a safe program, `I` a finite
set of facts and `A` a list of domain elements containing every entry of every tuple of `I`
and every constant of every rule of `P`. Then the immediate consequences of `P` on the
bounded construction `↑I ∪ ↑(P.possibleIDB A)` lie in the bounded construction. This repeats
the closure argument of `Program.lfp_immConseq_subset`. -/
theorem Program.conseq_iUnion_possibleIDB_subset (P : Program) (hP : P.Safe) (I : Finset Fact)
    (A : List ℕ) (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A)
    (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) :
    P.conseq (↑I ∪ ↑(P.possibleIDB A)) ⊆ ↑I ∪ ↑(P.possibleIDB A) := by
  rintro f ⟨R, hR, σ, hb, rfl⟩
  refine Set.mem_union_right _ ?_
  rw [Finset.mem_coe]
  unfold Program.possibleIDB
  rw [List.mem_toFinset, List.mem_flatMap]
  refine ⟨R, hR, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  apply mem_tuples_of_forall_mem
  · exact List.length_map (Term.eval σ)
  · intro c hc
    rw [List.mem_map] at hc
    obtain ⟨t, ht, hct⟩ := hc
    rw [← hct]
    exact eval_head_mem P hP I A hI hA R hR σ hb t ht

/-- **The bounded construction is a model.** Let `P` be a safe program, `I` a finite set of
facts and `A` a list of domain elements containing every entry of every tuple of `I` and every
constant of every rule of `P`. Then the bounded construction `↑I ∪ ↑(P.possibleIDB A)` is a
model of `P`. -/
theorem Program.isModel_iUnion_possibleIDB (P : Program) (hP : P.Safe) (I : Finset Fact)
    (A : List ℕ) (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A)
    (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) :
    P.IsModel (↑I ∪ ↑(P.possibleIDB A)) :=
  (P.isModel_iff_conseq_subset _).mpr (P.conseq_iUnion_possibleIDB_subset hP I A hI hA)

/-- **The minimum model lies in the bounded construction.** Let `P` be a safe program, `I` a
finite set of facts and `A` a list of domain elements containing every entry of every tuple of
`I` and every constant of every rule of `P`. Then `↑I ⊆ P.minModel ↑I` and
`P.minModel ↑I ⊆ ↑I ∪ ↑(P.possibleIDB A)`. -/
theorem Program.minModel_subset_iUnion_possibleIDB (P : Program) (hP : P.Safe) (I : Finset Fact)
    (A : List ℕ) (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A)
    (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) :
    ↑I ⊆ P.minModel ↑I ∧ P.minModel ↑I ⊆ ↑I ∪ ↑(P.possibleIDB A) := by
  refine ⟨(P.isLeast_minModel ↑I).1.1, ?_⟩
  rw [← P.lfp_immConseq_eq_minModel]
  exact P.lfp_immConseq_subset hP I A hI hA

/-- Every entry of the tuple of a possible intensional fact is in `A`: a fact of
`P.possibleIDB A` has its tuple drawn from `tuples A _`. -/
theorem Program.mem_possibleIDB (P : Program) (A : List ℕ) (f : Fact)
    (hf : f ∈ P.possibleIDB A) : ∀ c ∈ f.2, c ∈ A :=
  mem_of_mem_possibleIDB_tuple P A f hf

/-- Membership in `P.possibleIDB A` unfolds to the defining data: `f` is a possible
intensional fact exactly when its relation is the head relation of some rule `R` of `P` and
its tuple is a tuple over `A` of the head length of `R`. -/
theorem Program.mem_possibleIDB_iff (P : Program) (A : List ℕ) (f : Fact) :
    f ∈ P.possibleIDB A ↔
      ∃ R ∈ P, R.rel = f.1 ∧ f.2 ∈ tuples A R.query.head.length := by
  unfold Program.possibleIDB
  rw [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨R, hR, hmap⟩
    rw [List.mem_map] at hmap
    obtain ⟨t, ht, rfl⟩ := hmap
    exact ⟨R, hR, rfl, ht⟩
  · rintro ⟨R, hR, hrel, ht⟩
    refine ⟨R, hR, List.mem_map.mpr ⟨f.2, ht, ?_⟩⟩
    exact Prod.ext hrel rfl

/-- Every possible intensional fact is over an intensional relation: the relation of a fact
of `P.possibleIDB A` heads a rule of `P`. -/
theorem Program.isIDB_of_mem_possibleIDB (P : Program) (A : List ℕ) (f : Fact)
    (hf : f ∈ P.possibleIDB A) : P.IsIDB f.1 := by
  obtain ⟨R, hR, hrel, -⟩ := (P.mem_possibleIDB_iff A f).mp hf
  exact ⟨R, hR, hrel⟩

/-- **The non-head part of the bounded construction is the input.** A fact of
`↑I ∪ ↑(P.possibleIDB A)` over a non-head relation of `P` is a fact of `I`, since possible
intensional facts are all over head relations of `P`. -/
theorem Program.edb_mem_of_mem_iUnion_possibleIDB (P : Program) (I : Finset Fact) (A : List ℕ)
    (e : Fact) (he : e ∈ (↑I ∪ ↑(P.possibleIDB A) : Set Fact)) (hEDB : ¬ P.IsIDB e.1) :
    e ∈ (↑I : Set Fact) := by
  obtain hInI | hInP := he
  · exact hInI
  · rw [Finset.mem_coe] at hInP
    exact absurd (P.isIDB_of_mem_possibleIDB A e hInP) hEDB

/-- **Facts of the minimum model draw their entries from `A`.** Let `P` be a safe program,
`I` a finite set of facts and `A` a list of domain elements containing every entry of every
tuple of `I` and every constant of every rule of `P`. Then every entry of the tuple of every
fact of `P.minModel ↑I` — in particular of every derived fact — is in `A`. -/
theorem Program.tuple_mem_of_mem_minModel (P : Program) (hP : P.Safe) (I : Finset Fact)
    (A : List ℕ) (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A)
    (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) (f : Fact)
    (hf : f ∈ P.minModel ↑I) : ∀ c ∈ f.2, c ∈ A := by
  have h := (P.minModel_subset_iUnion_possibleIDB hP I A hI hA).2 hf
  obtain hInI | hInP := h
  · rw [Finset.mem_coe] at hInI
    exact hI f hInI
  · rw [Finset.mem_coe] at hInP
    exact P.mem_possibleIDB A f hInP

/-- **Non-input facts of the minimum model are intensional.** Let `P` be a safe program, `I`
a finite set of facts and `A` a list of domain elements containing every entry of every tuple
of `I` and every constant of every rule of `P`. Then every fact of `P.minModel ↑I` outside
`I` is over a head relation of a rule of `P`. -/
theorem Program.isIDB_of_mem_minModel_of_not_mem (P : Program) (hP : P.Safe) (I : Finset Fact)
    (A : List ℕ) (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A)
    (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A) (f : Fact)
    (hf : f ∈ P.minModel ↑I) (hfI : f ∉ (↑I : Set Fact)) : P.IsIDB f.1 := by
  have h := (P.minModel_subset_iUnion_possibleIDB hP I A hI hA).2 hf
  obtain hInI | hInP := h
  · exact absurd hInI hfI
  · rw [Finset.mem_coe] at hInP
    exact P.isIDB_of_mem_possibleIDB A f hInP

/-- **Naive iteration stabilizes within the number of possible intensional facts.** Let `P` be a
safe program, `I` a finite set of facts and `A` a list of domain elements containing every entry
of every tuple of `I` and every constant of every rule of `P`. Then for every
`n ≥ (P.possibleIDB A).card`, the `n`-th iterate of `P.immConseq I` from `I` is the least
fixpoint of `P.immConseq I`. -/
theorem Program.iterate_immConseq_eq_lfp (P : Program) (hP : P.Safe) (I : Finset Fact)
    (A : List ℕ) (hI : ∀ f ∈ I, ∀ c ∈ f.2, c ∈ A) (hA : ∀ R ∈ P, ∀ c ∈ R.query.consts, c ∈ A)
    {n : ℕ} (hn : (P.possibleIDB A).card ≤ n) :
    (P.immConseq ↑I)^[n] ↑I = (P.immConseq ↑I).lfp := by
  classical
  have hsucc : ∀ m, (P.immConseq ↑I)^[m + 1] (↑I : Set Fact) =
      (P.immConseq ↑I) ((P.immConseq ↑I)^[m] ↑I) :=
    fun m => Function.iterate_succ_apply' _ m _
  have hchain : ∀ m, (P.immConseq ↑I)^[m] (↑I : Set Fact) ⊆
      (P.immConseq ↑I)^[m + 1] ↑I := by
    intro m
    induction m with
    | zero =>
      rw [hsucc]
      exact Set.subset_union_left
    | succ m ih =>
      rw [hsucc m] at ih
      rw [hsucc (m + 1), hsucc m]
      exact (P.immConseq ↑I).monotone ih
  have hle_lfp : ∀ m, (P.immConseq ↑I)^[m] (↑I : Set Fact) ⊆ (P.immConseq ↑I).lfp := by
    intro m
    induction m with
    | zero =>
      rw [Function.iterate_zero_apply]
      exact subset_lfp_immConseq P ↑I
    | succ m ih =>
      rw [hsucc m]
      exact (P.immConseq ↑I).map_le_lfp ih
  have hle_union : ∀ m, (P.immConseq ↑I)^[m] (↑I : Set Fact) ⊆
      ↑I ∪ ↑(P.possibleIDB A) :=
    fun m => (hle_lfp m).trans (P.lfp_immConseq_subset hP I A hI hA)
  have hex : ∃ m, m ≤ (P.possibleIDB A).card ∧
      (P.immConseq ↑I)^[m + 1] (↑I : Set Fact) = (P.immConseq ↑I)^[m] ↑I := by
    by_contra hcon
    have hne : ∀ m, m ≤ (P.possibleIDB A).card →
        (P.immConseq ↑I)^[m + 1] (↑I : Set Fact) ≠ (P.immConseq ↑I)^[m] ↑I :=
      fun m hm heq => hcon ⟨m, hm, heq⟩
    have hssub : ∀ m, m ≤ (P.possibleIDB A).card →
        (P.immConseq ↑I)^[m] (↑I : Set Fact) ⊂ (P.immConseq ↑I)^[m + 1] ↑I :=
      fun m hm => Set.ssubset_iff_subset_ne.mpr
        ⟨hchain m, fun heq => hne m hm heq.symm⟩
    have hgrows : ∀ m, m ≤ (P.possibleIDB A).card →
        ((P.possibleIDB A).filter (· ∈ (P.immConseq ↑I)^[m] (↑I : Set Fact))).card <
        ((P.possibleIDB A).filter (· ∈ (P.immConseq ↑I)^[m + 1] ↑I)).card := by
      intro m hm
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨he.1, hchain m he.2⟩
      · obtain ⟨e, he_new, he_old⟩ := Set.exists_of_ssubset (hssub m hm)
        have heI : e ∉ (↑I : Set Fact) :=
          fun hmem => he_old (subset_iterate_immConseq P ↑I m hmem)
        have heU := hle_union (m + 1) he_new
        obtain heI' | heP := heU
        · exact absurd heI' heI
        · rw [Finset.mem_coe] at heP
          intro heq
          have h1 : e ∈ (P.possibleIDB A).filter
              (· ∈ (P.immConseq ↑I)^[m + 1] (↑I : Set Fact)) :=
            Finset.mem_filter.mpr ⟨heP, he_new⟩
          rw [← heq] at h1
          exact he_old (Finset.mem_filter.mp h1).2
    have hcard : ∀ m, m ≤ (P.possibleIDB A).card + 1 →
        m ≤ ((P.possibleIDB A).filter
          (· ∈ (P.immConseq ↑I)^[m] (↑I : Set Fact))).card := by
      intro m
      induction m with
      | zero =>
        intro _
        exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        have hlt := hgrows m (by omega)
        omega
    have h1 := hcard ((P.possibleIDB A).card + 1) le_rfl
    have h2 := Finset.card_filter_le (P.possibleIDB A)
      (· ∈ (P.immConseq ↑I)^[(P.possibleIDB A).card + 1] (↑I : Set Fact))
    omega
  obtain ⟨m, hm_le, hstab⟩ := hex
  have hfix : (P.immConseq ↑I) ((P.immConseq ↑I)^[m] (↑I : Set Fact)) =
      (P.immConseq ↑I)^[m] ↑I := by
    rw [← hsucc m]
    exact hstab
  have hJm_eq_lfp : (P.immConseq ↑I)^[m] (↑I : Set Fact) = (P.immConseq ↑I).lfp := by
    apply le_antisymm
    · exact hle_lfp m
    · apply OrderHom.lfp_le
      rw [hfix]
  have hstable : ∀ k, (P.immConseq ↑I)^[m + k] (↑I : Set Fact) =
      (P.immConseq ↑I)^[m] ↑I := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e1 : (P.immConseq ↑I)^[m + (k + 1)] (↑I : Set Fact) =
          (P.immConseq ↑I) ((P.immConseq ↑I)^[m + k] ↑I) := hsucc _
      rw [e1, ih, hfix]
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [hstable k, hJm_eq_lfp]

/-- The facts of a database `D`, as a set of facts: the pairs `(r, t)` with `t ∈ D r`. -/
def ofDB (D : DB) : Set Fact :=
  {f | f.2 ∈ D f.1}

/-- The body of a conjunctive query with constants `Q` holds in the facts of a database `D`
under an assignment `σ` exactly when `σ` satisfies the body of `Q` in `D`. -/
theorem bodyHolds_ofDB (D : DB) (Q : Query) (σ : Assign) :
    BodyHolds (ofDB D) Q σ ↔ Satisfies D Q σ := by
  rfl

/-- **Rule bodies are conjunctive queries.** On the facts of a database `D`, the immediate
consequences of a rule `R` are the facts `(R.rel, t)` with `t` an answer of the conjunctive
query with constants `R.query` on `D`. -/
theorem Rule.conseq_ofDB (R : Rule) (D : DB) :
    R.conseq (ofDB D) = {f | f.1 = R.rel ∧ f.2 ∈ answers D R.query} := by
  ext ⟨r, t⟩
  simp only [Rule.conseq, answers, Set.mem_ofPred_eq, bodyHolds_ofDB, Prod.mk.injEq]
  constructor
  · rintro ⟨σ, hσ, hrel, hhead⟩
    exact ⟨hrel.symm, σ, hσ, hhead⟩
  · rintro ⟨hrel, σ, hσ, hhead⟩
    exact ⟨σ, hσ, hrel.symm, hhead⟩

end Cslib.Databases.Datalog
