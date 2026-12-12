/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CookReckhowProperties
public import CSLibExt.Logics.Propositional.NaturalDeduction.FunctionalCompleteness

@[expose] public section

namespace MathlibExt.Logic.FregeProofSystemWanted

open Cslib.Logic.LegacyPL (Proposition)

/-- Formulas for Frege rule schemes: the repository's complete propositional basis on
natural-number variables and a distinguished falsum atom. -/
abbrev FregeFormula := Proposition (WithBot ℕ)

/-- Uniformly replace the natural-number variables of a Frege formula, leaving falsum fixed. -/
def substitute (σ : ℕ → FregeFormula) : FregeFormula → FregeFormula :=
  Proposition.subst (WithBot.recBotCoe (⊥ : FregeFormula) σ)

/-- Semantic consequence for finite lists of Frege formulas. -/
def SemanticallyEntails (Γ : List FregeFormula) (A : FregeFormula) : Prop :=
  ∀ v : WithBot ℕ → Bool, v ⊥ = false →
    (∀ B ∈ Γ, B.evalBool v = true) → A.evalBool v = true

/-- A Frege rule scheme, with a finite list of premise schemes and one conclusion scheme.
An empty premise list is an axiom scheme. -/
structure FregeRule where
  /-- The premise schemes. -/
  premises : List FregeFormula
  /-- The conclusion scheme. -/
  conclusion : FregeFormula
  deriving DecidableEq

namespace FregeRule

/-- An instance of a rule scheme whose instantiated premises all occur among the earlier lines. -/
def IsInstance (r : FregeRule) (earlier : List FregeFormula) (A : FregeFormula) : Prop :=
  ∃ σ : ℕ → FregeFormula,
    substitute σ r.conclusion = A ∧ ∀ B ∈ r.premises, substitute σ B ∈ earlier

/-- A rule scheme is sound when every substitution instance preserves truth. -/
def IsSound (r : FregeRule) : Prop :=
  ∀ σ : ℕ → FregeFormula,
    SemanticallyEntails (r.premises.map (substitute σ)) (substitute σ r.conclusion)

end FregeRule

/-- The number of unit and variable occurrences in a Frege formula. -/
def formulaSize : FregeFormula → ℕ
  | .atom _ => 1
  | .and A B | .or A B | .imp A B => formulaSize A + formulaSize B

/-- The five notions specified by the definition of Frege proof systems. -/
structure FregeNotions where
  /-- Which finite rule collections are Frege systems. -/
  IsSystem : Finset FregeRule → Prop
  /-- Which formula sequences are derivations from a premise list. -/
  IsDerivation : Finset FregeRule → List FregeFormula → List FregeFormula → Prop
  /-- Which formula sequences are proofs of a formula. -/
  IsProof : Finset FregeRule → FregeFormula → List FregeFormula → Prop
  /-- The number of lines in a derivation. -/
  length : List FregeFormula → ℕ
  /-- The number of unit and variable occurrences in a derivation. -/
  size : List FregeFormula → ℕ

/-- **Frege proof systems.** Formulas use natural-number variables, falsum, conjunction,
disjunction and implication; negation is implication to falsum. This is the repository's
functionally complete propositional basis used by its Cook–Reckhow specialization.

A rule scheme has finitely many premise schemes and one conclusion scheme, so the tuple is
nonempty; a rule with no premises is an axiom scheme. A finite rule collection is a Frege
system exactly when every substitution instance of every rule is sound and it is
implicationally complete: every semantic consequence of a finite premise list has a
derivation.

A derivation is a sequence in which each line is either one of the given premises or the
conclusion of one common substitution instance of a system rule whose instantiated premises
occur earlier in the sequence. A proof is a derivation from no premises whose last line is the
proved formula. Derivation length is its number of lines. Its size is the total number of
falsum and propositional-variable occurrences in all lines, the source's unit-and-variable
measure.

Source: Paola Bruscoli and Alessio Guglielmi, "On the proof complexity of deep inference",
ACM Transactions on Computational Logic 10(2):14, 2009, Definition 4.1,
https://doi.org/10.1145/1462179.1462186. -/
public def_wanted fregeProofSystems :
    { N : FregeNotions //
      (∀ F, N.IsSystem F ↔
        (∀ r ∈ F, r.IsSound) ∧
        ∀ Γ A, SemanticallyEntails Γ A →
          ∃ d, N.IsDerivation F Γ d ∧ d.getLast? = some A) ∧
      (∀ F Γ d, N.IsDerivation F Γ d ↔
        ∀ i : Fin d.length,
          d.get i ∈ Γ ∨ ∃ r ∈ F, r.IsInstance (d.take i) (d.get i)) ∧
      (∀ F A d, N.IsProof F A d ↔
        N.IsDerivation F [] d ∧ d.getLast? = some A) ∧
      (∀ d, N.length d = d.length) ∧
      ∀ d, N.size d = (d.map formulaSize).sum }

end MathlibExt.Logic.FregeProofSystemWanted

end
