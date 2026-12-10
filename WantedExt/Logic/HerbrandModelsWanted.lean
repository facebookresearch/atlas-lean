/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Satisfiability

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

/-- A set of universally closed first-order clauses without equality, over a signature
containing a constant symbol, has a nonempty model if and only if it has a Herbrand model:
a structure whose universe is the ground terms and in which every ground term denotes itself.
The set of clauses and the signature need not be finite.

Sources: U. Waldmann, *Automated Reasoning*, lecture notes, 2019/20, §§3.7 and 3.11,
Theorem 3.35, <https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf>;
M. Fitting, *First-Order Logic and Automated Theorem Proving*, second edition, Springer, 1996. -/
public theorem_wanted herbrand_model_iff_isSatisfiable
    (L : Language.{u, v}) [hconstants : Nonempty L.Constants]
    (S : Set (Σ n : ℕ, L.Formula (Fin n)))
    (hclauses : ∀ c ∈ S, IsEqualityFreeClause c.2) :
    (universalClosureTheory L S).IsSatisfiable ↔
      ∃ herbrand : L.Structure (L.Term Empty),
        letI := herbrand
        (L.Term Empty) ⊨ universalClosureTheory L S ∧
          ∀ t : L.Term Empty, t.realize (Empty.elim : Empty → L.Term Empty) = t

end MathlibExt.Logic.HerbrandModelsWanted
