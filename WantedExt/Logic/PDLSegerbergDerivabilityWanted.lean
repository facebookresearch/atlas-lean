/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.PDL.Basic
public import Mathlib.Logic.Relation

/-!
# Segerberg derivability for PDL

Segerberg's Hilbert-style deductive system for propositional dynamic logic: `⊢_S φ`
holds when `φ` belongs to the least set of PDL formulas containing every classical
tautology instance and every instance of the seven PDL schemas, closed under modus
ponens and generalization. The syntax is `Cslib.PDL.Formula` and `Cslib.PDL.Program`
from `CSLibExt/Logics/PDL/Basic.lean`, with primitive box, implication, and falsity;
the remaining Boolean connectives are classical abbreviations.
-/

@[expose] public section

namespace Cslib.PDL.SegerbergWanted

open Cslib.PDL

universe v w

/-- **Negation.** `pdlNot φ` is the classical abbreviation `φ → ⊥`. -/
def pdlNot {Atom Label : Type*} (φ : Formula Atom Label) : Formula Atom Label :=
  Formula.imp φ Formula.bot

/-- **Conjunction.** `pdlAnd φ ψ` is the classical abbreviation `¬(φ → ¬ψ)`. -/
def pdlAnd {Atom Label : Type*} (φ ψ : Formula Atom Label) : Formula Atom Label :=
  pdlNot (Formula.imp φ (pdlNot ψ))

/-- **Biconditional.** `pdlIff φ ψ` is the classical abbreviation
`(φ → ψ) ∧ (ψ → φ)`. -/
def pdlIff {Atom Label : Type*} (φ ψ : Formula Atom Label) : Formula Atom Label :=
  pdlAnd (Formula.imp φ ψ) (Formula.imp ψ φ)

/-- **Propositional skeletons.** Tautology schemas written with propositional variables
(indexed by `Nat`), falsity, and implication; implication and falsity are functionally
complete, so every classical tautology schema is represented. -/
inductive PropSkeleton where
  | var (n : Nat) : PropSkeleton
  | bot : PropSkeleton
  | imp (φ ψ : PropSkeleton) : PropSkeleton

/-- **Boolean evaluation of skeletons.** Evaluate a skeleton under a Boolean valuation
of its variables, with implication as Boolean implication. -/
def evalSkeleton (v : Nat → Bool) : PropSkeleton → Bool
  | .var n => v n
  | .bot => false
  | .imp φ ψ => (!(evalSkeleton v φ)) || (evalSkeleton v ψ)

/-- **Classical tautologies.** A skeleton is a tautology when it evaluates to `true`
under every Boolean valuation of its variables. -/
def IsTautology (s : PropSkeleton) : Prop :=
  ∀ v : Nat → Bool, evalSkeleton v s = true

/-- **Substitution of PDL formulas into skeletons.** Replace each variable `n` by the
PDL formula `σ n`, leaving falsity and implication fixed. -/
def substSkeleton {Atom Label : Type*} (σ : Nat → Formula Atom Label) :
    PropSkeleton → Formula Atom Label
  | .var n => σ n
  | .bot => Formula.bot
  | .imp φ ψ => Formula.imp (substSkeleton σ φ) (substSkeleton σ ψ)

/-- **Tautology instances.** A PDL formula obtained by substituting PDL formulas for
the variables of a classical tautology schema. -/
def IsTautologyInstance {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (s : PropSkeleton) (σ : Nat → Formula Atom Label),
    IsTautology s ∧ substSkeleton σ s = φ

/-- **K schema.** Instances of `[α](φ → ψ) → ([α]φ → [α]ψ)`. -/
def IsAxiomK {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (α : Program Atom Label) (ψ χ : Formula Atom Label),
    φ = Formula.imp (Formula.box α (Formula.imp ψ χ))
      (Formula.imp (Formula.box α ψ) (Formula.box α χ))

/-- **Box-and schema.** Instances of `[α](φ ∧ ψ) ↔ ([α]φ ∧ [α]ψ)`. -/
def IsAxiomBoxAnd {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (α : Program Atom Label) (ψ χ : Formula Atom Label),
    φ = pdlIff (Formula.box α (pdlAnd ψ χ))
      (pdlAnd (Formula.box α ψ) (Formula.box α χ))

/-- **Choice schema.** Instances of `[α ∪ β]φ ↔ ([α]φ ∧ [β]φ)`. -/
def IsAxiomChoice {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (α β : Program Atom Label) (ψ : Formula Atom Label),
    φ = pdlIff (Formula.box (Program.choice α β) ψ)
      (pdlAnd (Formula.box α ψ) (Formula.box β ψ))

/-- **Sequence schema.** Instances of `[α;β]φ ↔ [α][β]φ`. -/
def IsAxiomSeq {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (α β : Program Atom Label) (ψ : Formula Atom Label),
    φ = pdlIff (Formula.box (Program.seq α β) ψ)
      (Formula.box α (Formula.box β ψ))

/-- **Test schema.** Instances of `[ψ?]φ ↔ (ψ → φ)`. -/
def IsAxiomTest {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (ψ χ : Formula Atom Label),
    φ = pdlIff (Formula.box (Program.test ψ) χ) (Formula.imp ψ χ)

/-- **Star-unfold schema.** Instances of `[α*]φ ↔ (φ ∧ [α][α*]φ)`. -/
def IsAxiomStarUnfold {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (α : Program Atom Label) (ψ : Formula Atom Label),
    φ = pdlIff (Formula.box (Program.star α) ψ)
      (pdlAnd ψ (Formula.box α (Formula.box (Program.star α) ψ)))

/-- **Induction schema.** Instances of `(φ ∧ [α*](φ → [α]φ)) → [α*]φ`. -/
def IsAxiomInduction {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  ∃ (α : Program Atom Label) (ψ : Formula Atom Label),
    φ = Formula.imp
      (pdlAnd ψ (Formula.box (Program.star α)
        (Formula.imp ψ (Formula.box α ψ))))
      (Formula.box (Program.star α) ψ)

/-- **Segerberg axioms.** A formula is a Segerberg axiom when it is an instance of one
of the seven PDL schemas. -/
def IsSegerbergAxiom {Atom Label : Type*} (φ : Formula Atom Label) : Prop :=
  IsAxiomK φ ∨ IsAxiomBoxAnd φ ∨ IsAxiomChoice φ ∨ IsAxiomSeq φ ∨
    IsAxiomTest φ ∨ IsAxiomStarUnfold φ ∨ IsAxiomInduction φ

/-- **Segerberg-closed sets.** A set of formulas (as a predicate) containing every
tautology instance and every Segerberg axiom, and closed under modus ponens and
generalization. -/
def IsSegerbergClosed {Atom Label : Type*} (S : Formula Atom Label → Prop) : Prop :=
  (∀ (φ : Formula Atom Label), IsTautologyInstance φ → S φ) ∧
  (∀ (φ : Formula Atom Label), IsSegerbergAxiom φ → S φ) ∧
  (∀ (φ ψ : Formula Atom Label), S φ → S (Formula.imp φ ψ) → S ψ) ∧
  (∀ (α : Program Atom Label) (φ : Formula Atom Label),
    S φ → S (Formula.box α φ))

/-- **Segerberg derivability for PDL.** The derivability predicate `⊢_S`: membership in
the least set of PDL formulas containing every tautology instance and every instance of
the seven schemas (K, box-and, choice, sequence, test, star-unfold, induction), closed
under modus ponens and under generalization from theoremhood. -/
structure SegerbergDerivability (Atom : Type v) (Label : Type w) where
  /-- The derivability predicate: `derives φ` means `⊢_S φ`. -/
  derives : Formula Atom Label → Prop
  /-- Every tautology instance is derivable. -/
  tautology_mem : ∀ (φ : Formula Atom Label), IsTautologyInstance φ → derives φ
  /-- Every K instance is derivable. -/
  axK_mem : ∀ (φ : Formula Atom Label), IsAxiomK φ → derives φ
  /-- Every box-and instance is derivable. -/
  axBoxAnd_mem : ∀ (φ : Formula Atom Label), IsAxiomBoxAnd φ → derives φ
  /-- Every choice instance is derivable. -/
  axChoice_mem : ∀ (φ : Formula Atom Label), IsAxiomChoice φ → derives φ
  /-- Every sequence instance is derivable. -/
  axSeq_mem : ∀ (φ : Formula Atom Label), IsAxiomSeq φ → derives φ
  /-- Every test instance is derivable. -/
  axTest_mem : ∀ (φ : Formula Atom Label), IsAxiomTest φ → derives φ
  /-- Every star-unfold instance is derivable. -/
  axStarUnfold_mem : ∀ (φ : Formula Atom Label), IsAxiomStarUnfold φ → derives φ
  /-- Every induction instance is derivable. -/
  axInduction_mem : ∀ (φ : Formula Atom Label), IsAxiomInduction φ → derives φ
  /-- Derivability is closed under modus ponens. -/
  mp_closed : ∀ (φ ψ : Formula Atom Label),
    derives φ → derives (Formula.imp φ ψ) → derives ψ
  /-- Derivability is closed under generalization from theoremhood: from `⊢_S φ`
  infer `⊢_S [α]φ`. -/
  gen_closed : ∀ (α : Program Atom Label) (φ : Formula Atom Label),
    derives φ → derives (Formula.box α φ)
  /-- Derivability is the least such set: it is contained in every Segerberg-closed
  set. -/
  least : ∀ (S : Formula Atom Label → Prop), IsSegerbergClosed S →
    ∀ (φ : Formula Atom Label), derives φ → S φ

/-- **Segerberg derivability for PDL.** `⊢_S φ` holds when `φ` is a member of the least
set of PDL formulas containing every instance of a classical propositional tautology
schema (PDL formulas substituted for its variables) and every instance of the seven
schemas — `[α](φ → ψ) → ([α]φ → [α]ψ)`, `[α](φ ∧ ψ) ↔ ([α]φ ∧ [α]ψ)`,
`[α ∪ β]φ ↔ ([α]φ ∧ [β]φ)`, `[α;β]φ ↔ [α][β]φ`, `[ψ?]φ ↔ (ψ → φ)`,
`[α*]φ ↔ (φ ∧ [α][α*]φ)`, `(φ ∧ [α*](φ → [α]φ)) → [α*]φ` — closed under modus
ponens and under generalization from theoremhood.

Sources: D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic*, MIT Press, 2000, Axiom
System 5.5, pp. 173–174,
https://direct.mit.edu/books/book/1973/chapter/53894/Propositional-Dynamic-Logic;
Cornell CS 6861, Handout B, *Propositional Dynamic Logic*, April 6, 2024, §2,
pp. 4–5 (diamond presentation), Theorem 3(ii)–(viii), (xiii), p. 5, with the modal
duals on p. 6, https://www.cs.cornell.edu/courses/cs6861/2024sp/Handouts/PDL.pdf. -/
public def_wanted segerbergDerivability (Atom : Type v) (Label : Type w) :
    SegerbergDerivability Atom Label

end Cslib.PDL.SegerbergWanted
