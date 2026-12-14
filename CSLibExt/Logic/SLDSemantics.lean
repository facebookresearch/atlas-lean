/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Logic.SLDResolution
public import Mathlib.ModelTheory.Semantics

/-!
# Correct answers and implication trees for SLD resolution

The least model of all term instances is a first-order term model. A correct answer
therefore gives an implication tree for every atom of the substituted query. These
semantic facts do not assume the lifting theorem for most general unifiers.
-/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}}

/-- View an SLD atom as a first-order formula with free variables numbered by `ℕ`.

Source: [Strass, *Correctness of SLD Resolution* (Lecture 4, truth of atoms and
universal closure, slides 7–10)][strass2026sldcorrectness]. -/
def atomFormula (a : Atom L) : L.Formula ℕ :=
  a.predicate.formula a.args

/-- A definite clause is the implication from the conjunction of its body to its head.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, truth of clauses, slides 7–10)][strass2026sldcorrectness]. -/
def clauseFormula (c : Clause L) : L.Formula ℕ :=
  (c.2.map atomFormula).foldr BoundedFormula.imp (atomFormula c.1)

/-- The ground instances of a program use the same ground substitution throughout each
input clause. The representation of a ground substitution leaves no variables in any image.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, ground instances and Lemma 4.26, slides 19 and 25)][strass2026sldcorrectness]. -/
def groundInstances (P : Set (Clause L)) : Set (DefiniteClause (Atom L)) :=
  {c | ∃ cl ∈ P, ∃ σ : Substitution L, (∀ x, (σ x).varFinset = ∅) ∧
    c.head = cl.1.subst σ ∧ c.body = cl.2.map fun a ↦ a.subst σ}

/-- An answer substitution is correct if every atom in the substituted query is true under
all variable assignments in every nonempty structure satisfying all program clauses.

Source: [Strass, *Correctness of SLD Resolution* (Lecture 4, slides 5 and 10;
Theorem 4.13, slide 30)][strass2026sldcorrectness]. -/
def CorrectAnswer (P : Set (Clause L)) (Q : Query L) (θ : Substitution L) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Nonempty M],
    (∀ c ∈ P, ∀ valuation : ℕ → M, (clauseFormula c).Realize valuation) →
    ∀ A ∈ Q, ∀ valuation : ℕ → M, (atomFormula (A.subst θ)).Realize valuation

/-- All term instances of the clauses of a program, including clauses with variables.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, term instances and Lemma 4.7, slides 19–20 and 24)][strass2026sldcorrectness]. -/
def termInstances (P : Set (Clause L)) : Set (DefiniteClause (Atom L)) :=
  {c | ∃ cl ∈ P, ∃ σ : Substitution L,
    c.head = cl.1.subst σ ∧ c.body = cl.2.map fun a ↦ a.subst σ}

/-- An implication tree reaches an atom by a clause of `P`, with a subtree rooted at
each member of its body. A fact produces a leaf.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, implication trees and Lemma 4.12, slides 22–24)][strass2026sldcorrectness].
The formulation over arbitrary atoms states the closure property separately from instantiation. -/
inductive HasImplicationTree {α : Type*} (P : Set (DefiniteClause α)) : α → Prop
  | node {c} (hc : c ∈ P) (children : ∀ B ∈ c.body, HasImplicationTree P B) :
      HasImplicationTree P c.head

/-- The atoms with implication trees for a set of clauses are exactly its least model.
This applies to all term instances and also to ground instances.

Source: derived here from [Strass, *Correctness of SLD Resolution*
(Lecture 4, Lemmas 4.12 and 4.28, slides 24–25)][strass2026sldcorrectness] and
[Strass, *Least Herbrand Models* (Lecture 5, Theorem 4.29, slide 7)][strass2026herbrand]. -/
lemma hasImplicationTree_iff_mem_leastModel {α : Type*} {P : Set (DefiniteClause α)} {A : α} :
    HasImplicationTree P A ↔ A ∈ leastModel P := by
  have least := (leastModel_characterization P).2.1
  constructor
  · intro h
    induction h with
    | node hc _ ih => exact least.1 _ hc ih
  · intro h
    have model : IsModel P {B | HasImplicationTree P B} := fun _ hc hb => .node hc hb
    exact least.2 model h

@[instance_reducible]
private def termStructure (I : Set (Atom L)) : L.Structure (L.Term ℕ) where
  funMap f args := .func f args
  RelMap R args := (⟨_, R, args⟩ : Atom L) ∈ I

private lemma termStructure_realize_term (I : Set (Atom L)) (σ : Substitution L) (t : L.Term ℕ) :
    @Term.realize L (L.Term ℕ) (termStructure I) ℕ σ t = t.subst σ := by
  let : L.Structure (L.Term ℕ) := termStructure I
  induction t with
  | var x => rfl
  | func f ts ih =>
      rw [Term.realize_func]
      exact congrArg (Term.func f) (funext ih)

private lemma atom_subst_id (A : Atom L) : A.subst Term.var = A := by
  have term_id (t : L.Term ℕ) : t.subst Term.var = t := by
    induction t with
    | var x => rfl
    | func f ts ih => exact congrArg (Term.func f) (funext ih)
  simp only [Atom.subst, term_id]

private lemma termStructure_realize_atom (I : Set (Atom L)) (σ : Substitution L) (A : Atom L) :
    @Formula.Realize L (L.Term ℕ) (termStructure I) ℕ (atomFormula A) σ ↔ A.subst σ ∈ I := by
  let : L.Structure (L.Term ℕ) := termStructure I
  rw [atomFormula, Formula.realize_rel]
  change (⟨A.arity, A.predicate, fun i => @Term.realize L (L.Term ℕ)
    (termStructure I) ℕ σ (A.args i)⟩ : Atom L) ∈ I ↔ A.subst σ ∈ I
  simp only [termStructure_realize_term, Atom.subst]

private lemma realize_clause_iff {M : Type*} [L.Structure M] (c : Clause L) (valuation : ℕ → M) :
    (clauseFormula c).Realize valuation ↔
      (∀ A ∈ c.2, (atomFormula A).Realize valuation) → (atomFormula c.1).Realize valuation := by
  simpa only [clauseFormula, Formula.Realize, List.forall_mem_map, iff_iff_eq] using
    BoundedFormula.realize_foldr_imp (c.2.map atomFormula) (atomFormula c.1) valuation default

private lemma realize_atom_subst {M : Type*} [L.Structure M]
    (A : Atom L) (σ : Substitution L) (valuation : ℕ → M) :
    (atomFormula (A.subst σ)).Realize valuation ↔
      (atomFormula A).Realize (fun x => (σ x).realize valuation) := by
  simp only [atomFormula, Atom.subst, Formula.realize_rel, Term.realize_subst]

private lemma termStructure_models (P : Set (Clause L)) (c : Clause L) (hc : c ∈ P)
    (σ : Substitution L) :
    @Formula.Realize L (L.Term ℕ) (termStructure (leastModel (termInstances P))) ℕ
      (clauseFormula c) σ := by
  let I := leastModel (termInstances P)
  let : L.Structure (L.Term ℕ) := termStructure I
  change (clauseFormula c).Realize σ
  apply (realize_clause_iff c σ).2
  intro hb
  apply (termStructure_realize_atom I σ c.1).2
  let instCl : DefiniteClause (Atom L) := ⟨c.1.subst σ, c.2.map fun A => A.subst σ⟩
  have model : IsModel (termInstances P) I := (leastModel_characterization _).2.1.1
  exact model instCl ⟨c, hc, σ, rfl, rfl⟩ (by
    intro A hA
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
    exact (termStructure_realize_atom I σ B).1 (hb B hB))

/-- For a correct answer substitution, all atoms of the substituted query have term
implication trees. The model of terms with natural-numbered variables suffices for this
implication, so no constant symbol is required.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, Lemmas 4.7 and 4.12, slide 24, and proof of Theorem 4.13,
slide 30)][strass2026sldcorrectness]. -/
lemma CorrectAnswer.hasImplicationTree {P : Set (Clause L)} {Q : Query L} {θ : Substitution L}
    (h : CorrectAnswer.{u, v, u} P Q θ) {A : Atom L} (hA : A ∈ Q) :
    HasImplicationTree (termInstances P) (A.subst θ) := by
  let I := leastModel (termInstances P)
  let : L.Structure (L.Term ℕ) := termStructure I
  have : Nonempty (L.Term ℕ) := ⟨.var 0⟩
  have hr := h (L.Term ℕ) (termStructure_models P) A hA Term.var
  apply hasImplicationTree_iff_mem_leastModel.2
  simpa only [atom_subst_id] using (termStructure_realize_atom I Term.var (A.subst θ)).1 hr

private lemma realize_of_mem_leastModel {M : Type*} [L.Structure M]
    {P : Set (Clause L)} {instances : Set (DefiniteClause (Atom L))}
    (hInstances : instances ⊆ termInstances P)
    (hP : ∀ c ∈ P, ∀ valuation : ℕ → M, (clauseFormula c).Realize valuation)
    {A : Atom L} (hA : A ∈ leastModel instances) (valuation : ℕ → M) :
    (atomFormula A).Realize valuation := by
  let I : Set (Atom L) := {B | ∀ v : ℕ → M, (atomFormula B).Realize v}
  have model : IsModel instances I := by
    intro c hc hbody v
    obtain ⟨cl, hcl, σ, hh, hb⟩ := hInstances hc
    rw [hh]
    apply (realize_atom_subst cl.1 σ v).2
    apply (realize_clause_iff _ _).1 (hP cl hcl (fun x => (σ x).realize v))
    intro D hD
    have hm : D.subst σ ∈ c.body := by rw [hb]; exact List.mem_map.mpr ⟨D, hD, rfl⟩
    exact (realize_atom_subst D σ v).1 (hbody _ hm v)
  exact (leastModel_characterization instances).2.1.2 model hA valuation

/-- If every atom in the substituted query has a term implication tree, the answer
substitution is correct in every nonempty model of the clauses. Combined with the term
model construction this characterizes correctness by implication trees.

Source: derived here from [Strass, *Correctness of SLD Resolution*
(Lecture 4, implication trees and term interpretations, slides 22–24)][strass2026sldcorrectness]. -/
lemma correctAnswer_of_hasImplicationTrees {P : Set (Clause L)} {Q : Query L} {θ : Substitution L}
    (h : ∀ A ∈ Q, HasImplicationTree (termInstances P) (A.subst θ)) :
    CorrectAnswer.{u, v, w} P Q θ := by
  intro M _ _ hP A hA valuation
  exact realize_of_mem_leastModel (fun _ hi => hi) hP
    (hasImplicationTree_iff_mem_leastModel.1 (h A hA)) valuation

/-- Membership in the least model of the ground instances gives a correct answer to the
singleton query, with the identity substitution. The forward implication holds without
requiring a constant symbol; a constant is needed for the full ground characterization.

Source: [Strass, *Least Herbrand Models*
(Lecture 5, Theorems 4.29 and 4.37, slides 7 and 22)][strass2026herbrand]. -/
lemma correctAnswer_of_mem_leastGroundModel {P : Set (Clause L)} {A : Atom L}
    (h : A ∈ leastModel (groundInstances P)) : CorrectAnswer.{u, v, w} P [A] Term.var := by
  intro M _ _ hP B hB valuation
  obtain rfl : B = A := by simpa using hB
  have hsub : groundInstances P ⊆ termInstances P := by
    rintro _ ⟨cl, hcl, σ, _, hh, hb⟩
    exact ⟨cl, hcl, σ, hh, hb⟩
  rw [atom_subst_id]
  exact realize_of_mem_leastModel hsub hP h valuation

/-- One answer is at least as general as another on the original query if a
finite-support substitution on its remaining variables produces the other answer
on each variable of that query. Values outside the original query are not compared.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, Lemma 4.15 and Theorem 4.13, slides 29–30)][strass2026sldcorrectness], where the
computed answer is "at least as general as" the correct answer. The comparison on the query's
variables, that is, of the instances of the query, is derived here: the source's comparison of
whole substitutions, τ = θη (H. Strass, *Unification*, Lecture 2 of *Foundations of Logic
Programming*, TU Dresden, 2026, slide 13), can fail for answers restricted to the query's
variables. -/
def AnswerMoreGeneral (Q : Query L) (answer : (↑(queryVars Q)) → L.Term ℕ)
    (θ : Substitution L) : Prop :=
  ∃ τ : Substitution L, ({x | τ x ≠ Term.var x} : Set ℕ).Finite ∧
    ∀ x : ↑(queryVars Q), (answer x).subst τ = θ x.val

/-- Lifting the implication trees of an instance of a query means finding an SLD
refutation of the original query, following the specified history-dependent rule,
whose computed answer is at least as general as the instantiating substitution.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, Lemma 4.15, slides 28–29)][strass2026sldcorrectness]. Correctness is
implied by the implication-tree hypothesis (`correctAnswer_of_hasImplicationTrees`). -/
def LiftsImplicationTrees (P : Set (Clause L)) : Prop :=
  ∀ (Q : Query L) (θ : Substitution L),
    (∀ A ∈ Q, HasImplicationTree (termInstances P) (A.subst θ)) →
    ∀ R : SelectionRule P Q, ∃ d : List (Step L),
      Successful P Q d ∧ Via P Q R d ∧ AnswerMoreGeneral Q (computedAnswer Q d) θ

/-- Given lifting of term implication trees, every correct answer substitution to a
query admits a refutation following any selection rule with a computed answer at least
as general as the correct answer on the variables of the original query.

Source: [Strass, *Correctness of SLD Resolution*
(Lecture 4, Theorem 4.13 and its proof, slide 30)][strass2026sldcorrectness]. -/
theorem strongCompleteness_of_liftsImplicationTrees {P : Set (Clause L)}
    (lift : LiftsImplicationTrees P) {Q : Query L} {θ : Substitution L}
    (h : CorrectAnswer.{u, v, u} P Q θ) (R : SelectionRule P Q) :
    ∃ d : List (Step L),
      Successful P Q d ∧ Via P Q R d ∧ AnswerMoreGeneral Q (computedAnswer Q d) θ :=
  lift Q θ (fun _ => h.hasImplicationTree) R

/-- Lifting implication trees is equivalent to strong completeness: the semantic and
implication-tree hypotheses describe the same query instances.

Source: derived here from [Strass, *Correctness of SLD Resolution*
(Lecture 4, Lemma 4.15 and Theorem 4.13, slides 29–30)][strass2026sldcorrectness]. -/
theorem liftsImplicationTrees_iff_strongCompleteness (P : Set (Clause L)) :
    LiftsImplicationTrees P ↔
      ∀ (Q : Query L) (θ : Substitution L), CorrectAnswer.{u, v, u} P Q θ →
        ∀ R : SelectionRule P Q, ∃ d : List (Step L),
          Successful P Q d ∧ Via P Q R d ∧ AnswerMoreGeneral Q (computedAnswer Q d) θ := by
  refine ⟨fun lift _ _ h R => strongCompleteness_of_liftsImplicationTrees lift h R, ?_⟩
  intro strong Q θ h R
  exact strong Q θ (correctAnswer_of_hasImplicationTrees h) R

/-- Given lifting of term implication trees, every atom in the least model of the
program's ground instances has an SLD refutation following any selection rule.
In particular this gives the ground-atom consequence of strong completeness for a
signature with a constant symbol. The forward implication does not use that restriction.

Source: [Strass, *Least Herbrand Models*
(Lecture 5, Theorem 4.37, (i) implies (iii), slide 22)][strass2026herbrand].
The proof uses the semantic reduction of Lecture 4, Theorem 4.13. -/
theorem groundCompleteness_of_liftsImplicationTrees {P : Set (Clause L)}
    (lift : LiftsImplicationTrees P) {A : Atom L} (hA : A ∈ leastModel (groundInstances P))
    (R : SelectionRule P [A]) : ∃ d : List (Step L), Successful P [A] d ∧ Via P [A] R d := by
  obtain ⟨d, successful, via, _⟩ :=
    strongCompleteness_of_liftsImplicationTrees lift (correctAnswer_of_mem_leastGroundModel hA) R
  exact ⟨d, successful, via⟩

end Cslib.LogicProgramming.SLD
