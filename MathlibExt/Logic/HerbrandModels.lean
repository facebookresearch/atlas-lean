/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Herbrand models for equality-free clauses

`MathlibExt.Logic.HerbrandModelsWanted.IsEqualityFreeLiteral` and
`MathlibExt.Logic.HerbrandModelsWanted.IsEqualityFreeClause` describe relational literals
and their finite disjunctions.
`MathlibExt.Logic.HerbrandModelsWanted.universalClosureTheory` universally closes a set
of formulas in finite contexts.

## Main results

`MathlibExt.Logic.HerbrandModelsWanted.herbrand_model_iff_isSatisfiable` constructs a
model on ground terms from a nonempty model of equality-free clauses over a language
with a constant symbol. Functions construct terms and relations are pulled back along
ground-term evaluation; realization transfers for literals, disjunctions, and their
universal closures. Conversely, a constant makes the ground-term model nonempty.

Sources: U. Waldmann, *Automated Reasoning*, lecture notes, 2019/20, §§3.7 and 3.11,
Theorem 3.35, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, second edition, Springer, 1996.
-/

@[expose] public section

universe u v w

namespace MathlibExt.Logic.HerbrandModelsWanted

open FirstOrder FirstOrder.Language

/-- A relational atom or its negation, excluding equality atoms. -/
def IsEqualityFreeLiteral {L : Language.{u, v}} {α : Type w} (φ : L.Formula α) : Prop :=
  ∃ (n : ℕ) (R : L.Relations n) (ts : Fin n → L.Term α),
    φ = R.formula ts ∨ φ = (R.formula ts).not

/-- A finite disjunction of equality-free literals; the empty disjunction is false. -/
def IsEqualityFreeClause {L : Language.{u, v}} {α : Type w} (φ : L.Formula α) : Prop :=
  ∃ literals : List (L.Formula α),
    (∀ ψ ∈ literals, IsEqualityFreeLiteral ψ) ∧ φ = literals.foldr (· ⊔ ·) ⊥

/-- The theory obtained by universally closing every formula in a set of finite contexts. -/
def universalClosureTheory (L : Language.{u, v})
    (S : Set (Σ n : ℕ, L.Formula (Fin n))) : L.Theory :=
  (fun c : Σ n : ℕ, L.Formula (Fin n) ↦
    (BoundedFormula.relabel Sum.inr c.2).alls) '' S

private abbrev groundStructure (L : Language.{u, v}) (M : Type*) [L.Structure M] :
    L.Structure (L.Term Empty) where
  funMap := Term.func
  RelMap R ts := Structure.RelMap R (fun i => (ts i).realize (Empty.elim : Empty → M))

private theorem realize_groundStructure {L : Language.{u, v}} (M : Type*) [L.Structure M]
    {α : Type w} (t : L.Term α) (ρ : α → L.Term Empty) :
    let := groundStructure L M
    t.realize ρ = t.subst ρ := by
  let := groundStructure L M
  induction t with
  | var a => rfl
  | func f ts ih =>
    change Term.func f (fun i => (ts i).realize ρ) = Term.func f (fun i => (ts i).subst ρ)
    exact congrArg (Term.func f) (funext ih)

private theorem literal_realize {L : Language.{u, v}} (M : Type*) [L.Structure M]
    {α : Type w} {φ : L.Formula α} (hφ : IsEqualityFreeLiteral φ)
    (ρ : α → L.Term Empty) :
    let := groundStructure L M
    φ.Realize ρ ↔ φ.Realize (fun a => (ρ a).realize (Empty.elim : Empty → M)) := by
  let := groundStructure L M
  obtain ⟨n, R, ts, hφ⟩ := hφ
  have hrel : (R.formula ts).Realize ρ ↔
      (R.formula ts).Realize (fun a => (ρ a).realize (Empty.elim : Empty → M)) := by
    rw [Formula.realize_rel, Formula.realize_rel]
    change Structure.RelMap R
      (fun i => ((ts i).realize ρ).realize (Empty.elim : Empty → M)) ↔ _
    simp only [realize_groundStructure, Term.realize_subst]
  rcases hφ with rfl | rfl
  · exact hrel
  · simpa only [Formula.realize_not] using not_congr hrel

private theorem clause_realize {L : Language.{u, v}} (M : Type*) [L.Structure M]
    {α : Type w} {φ : L.Formula α} (hφ : IsEqualityFreeClause φ)
    (ρ : α → L.Term Empty) :
    let := groundStructure L M
    φ.Realize ρ ↔ φ.Realize (fun a => (ρ a).realize (Empty.elim : Empty → M)) := by
  let := groundStructure L M
  obtain ⟨literals, hliterals, rfl⟩ := hφ
  simp only [Formula.Realize, BoundedFormula.realize_foldr_sup]
  apply exists_congr
  intro ψ
  exact and_congr_right (fun hψ => literal_realize M (hliterals ψ hψ) ρ)

/-- A set of universally closed first-order clauses without equality, over a signature
containing a constant symbol, has a nonempty model if and only if it has a Herbrand model:
a structure whose universe is the ground terms and in which every ground term denotes itself.
The set of clauses and the signature need not be finite.

Sources: U. Waldmann, *Automated Reasoning*, lecture notes, 2019/20, §§3.7 and 3.11,
Theorem 3.35, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, second edition, Springer, 1996. -/
public theorem herbrand_model_iff_isSatisfiable
    (L : Language.{u, v}) [hconstants : Nonempty L.Constants]
    (S : Set (Σ n : ℕ, L.Formula (Fin n)))
    (hclauses : ∀ c ∈ S, IsEqualityFreeClause c.2) :
    (universalClosureTheory L S).IsSatisfiable ↔
      ∃ herbrand : L.Structure (L.Term Empty),
        letI := herbrand
        (L.Term Empty) ⊨ universalClosureTheory L S ∧
          ∀ t : L.Term Empty, t.realize (Empty.elim : Empty → L.Term Empty) = t := by
  constructor
  · rintro ⟨M⟩
    let := groundStructure L M
    refine ⟨groundStructure L M, ?_, ?_⟩
    · apply (Theory.model_iff _).mpr
      rintro _ ⟨⟨n, φ⟩, hc, rfl⟩
      simp only [Sentence.Realize, BoundedFormula.realize_alls]
      change ∀ ρ : Fin n → L.Term Empty,
        (BoundedFormula.relabel Sum.inr φ).Realize default ρ
      intro ρ
      rw [Formula.realize_relabel_sumInr]
      apply (clause_realize M (hclauses ⟨n, φ⟩ hc) ρ).mpr
      have hφ : M ⊨ (BoundedFormula.relabel Sum.inr φ).alls :=
        (universalClosureTheory L S).realize_sentence_of_mem (Set.mem_image_of_mem _ hc)
      have hall : ∀ v : Fin n → M, φ.Realize v := by
        simpa only [Sentence.Realize, BoundedFormula.realize_alls, Nat.add_zero,
          Formula.realize_relabel_sumInr] using hφ
      exact hall _
    · intro t
      induction t with
      | var a => exact a.elim
      | func f ts ih =>
        change Term.func f (fun i => (ts i).realize Empty.elim) = Term.func f ts
        exact congrArg (Term.func f) (funext ih)
  · rintro ⟨herbrand, hmodel, _⟩
    let := herbrand
    let : Nonempty (L.Term Empty) := nonempty_of_nonempty_constants L (L.Term Empty)
    let := hmodel
    exact Theory.Model.isSatisfiable (L.Term Empty)

end MathlibExt.Logic.HerbrandModelsWanted
