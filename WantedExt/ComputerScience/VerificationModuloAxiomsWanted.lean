/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.UninterpretedPrograms
public import WantedExt.ComputerScience.UninterpretedProgramsWanted

@[expose] public section

universe u v w

namespace UninterpretedPrograms.ModuloAxioms

def relationalLanguage {V : Type v} (S : Signature.{u, v} V)
    (R : Nat → Type u) : FirstOrder.Language.{u, u} :=
  ⟨S.language.Functions, R⟩

structure RelationalLiteral (V : Type v) (R : Nat → Type u) where
  arity : Nat
  relation : R arity
  arguments : Fin arity → V
  positive : Bool

def RelationalLiteral.negate {V : Type v} {R : Nat → Type u}
    (c : RelationalLiteral V R) : RelationalLiteral V R :=
  { c with positive := !c.positive }

abbrev RelationalCondition (V : Type v) (R : Nat → Type u) :=
  Condition V ⊕ RelationalLiteral V R

abbrev RelationalLetter {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u) :=
  Letter S ⊕ RelationalLiteral V R

def negateCondition {V : Type v} {R : Nat → Type u} :
    RelationalCondition V R → RelationalCondition V R
  | .inl c => .inl c.negate
  | .inr c => .inr c.negate

def assumeLetter {V : Type v} {S : Signature.{u, v} V} {R : Nat → Type u} :
    RelationalCondition V R → RelationalLetter S R
  | .inl c => .inl (.assume c)
  | .inr c => .inr c

inductive RelationalProgram {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u) where
  | base : Program S → RelationalProgram S R
  | assume : RelationalCondition V R → RelationalProgram S R
  | seq : RelationalProgram S R → RelationalProgram S R → RelationalProgram S R
  | branch : RelationalCondition V R → RelationalProgram S R →
      RelationalProgram S R → RelationalProgram S R
  | loop : RelationalCondition V R → RelationalProgram S R → RelationalProgram S R

open scoped Computability

def relationalExecutions {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u) :
    RelationalProgram S R → _root_.Language (RelationalLetter S R)
  | .base s => {ρ | ∃ σ ∈ executions S s, ρ = σ.map Sum.inl}
  | .assume c => {[assumeLetter c]}
  | .seq s₁ s₂ => relationalExecutions S R s₁ * relationalExecutions S R s₂
  | .branch c s₁ s₂ =>
      {[assumeLetter c]} * relationalExecutions S R s₁ +
        {[assumeLetter (negateCondition c)]} * relationalExecutions S R s₂
  | .loop c body =>
      ({[assumeLetter c]} * relationalExecutions S R body)∗ *
        {[assumeLetter (negateCondition c)]}

def algebraicTrace {V : Type v} {S : Signature.{u, v} V} {R : Nat → Type u}
    (ρ : List (RelationalLetter S R)) : List (Letter S) :=
  ρ.filterMap (fun l => match l with | .inl a => some a | .inr _ => none)

noncomputable def symbolicState {V : Type v} (S : Signature.{u, v} V)
    {R : Nat → Type u} (ρ : List (RelationalLetter S R)) : V → GroundTerm S :=
  computed S (algebraicTrace ρ)

abbrev RelationalInterpretation (R : Nat → Type u) (M : Type w) :=
  ∀ {n : Nat}, R n → (Fin n → M) → Prop

def RelationalLiteral.Holds {V : Type v} {R : Nat → Type u} {M : Type w}
    (relations : RelationalInterpretation R M) (state : V → M)
    (c : RelationalLiteral V R) : Prop :=
  if c.positive then relations c.relation (fun i => state (c.arguments i))
  else ¬ relations c.relation (fun i => state (c.arguments i))

def AxiomModel {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (M : Type w) [S.language.Structure M]
    (relations : RelationalInterpretation R M) : Prop :=
  letI : (relationalLanguage S R).Structure M :=
    { funMap := FirstOrder.Language.Structure.funMap (L := S.language)
      RelMap := relations }
  FirstOrder.Language.Theory.Model M A

def assumptionsHold {V : Type v} (S : Signature.{u, v} V) {R : Nat → Type u}
    (M : Type w) [S.language.Structure M] (relations : RelationalInterpretation R M)
    (ρ : List (RelationalLetter S R)) : Prop :=
  Feasible S M (algebraicTrace ρ) ∧
    ∀ (σ : List (RelationalLetter S R)) (c : RelationalLiteral V R),
      (σ ++ [Sum.inr c]).IsPrefix ρ →
        c.Holds relations (fun x => evaluate S (M := M) (symbolicState S σ x))

def FeasibleModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (ρ : List (RelationalLetter S R)) : Prop :=
  ∃ (M : Type (max u w)) (_ : Nonempty M) (str : S.language.Structure M)
    (relations : RelationalInterpretation R M),
    @AxiomModel _ S R A M str relations ∧ @assumptionsHold _ S R M str relations ρ

def EquivalentModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (σ : List (RelationalLetter S R))
    (t t' : GroundTerm S) : Prop :=
  ∀ (M : Type (max u w)) [Nonempty M] [S.language.Structure M]
    (relations : RelationalInterpretation R M),
    AxiomModel S R A M relations → assumptionsHold S M relations σ →
      evaluate S (M := M) t = evaluate S (M := M) t'

def MemoizingModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (ρ : List (RelationalLetter S R)) : Prop :=
  ∀ (σ : List (RelationalLetter S R)) (x : V) (n : Nat)
    (f : S.language.Functions (n + 1)) (args : Fin (n + 1) → V),
    (σ ++ [Sum.inl (Letter.apply (S := S) x f args)]).IsPrefix ρ →
    let t : GroundTerm S := .func f (fun i => symbolicState S σ (args i))
    (∃ t' ∈ terms S (algebraicTrace σ), EquivalentModulo.{u, v, w} S R A σ t t') →
      ∃ y, EquivalentModulo.{u, v, w} S R A σ t (symbolicState S σ y)

def EarlyAssumesModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (ρ : List (RelationalLetter S R)) : Prop :=
  ∀ (σ : List (RelationalLetter S R)) (c : RelationalCondition V R),
    (σ ++ [assumeLetter c]).IsPrefix ρ →
    ∀ t ∈ terms S (algebraicTrace σ),
      (¬ ∃ y, EquivalentModulo.{u, v, w} S R A σ t (symbolicState S σ y)) →
      ∀ t' ∈ terms S (algebraicTrace σ),
        EquivalentModulo.{u, v, w} S R A (σ ++ [assumeLetter c]) t t' →
          EquivalentModulo.{u, v, w} S R A σ t t'

def CoherentModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (ρ : List (RelationalLetter S R)) : Prop :=
  MemoizingModulo.{u, v, w} S R A ρ ∧ EarlyAssumesModulo.{u, v, w} S R A ρ

def ProgramCoherentModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (s : RelationalProgram S R) : Prop :=
  ∀ ρ ∈ relationalExecutions S R s, CoherentModulo.{u, v, w} S R A ρ

inductive RelationalPostcondition (V : Type v) (R : Nat → Type u) where
  | base : Postcondition V → RelationalPostcondition V R
  | relation : ∀ {n : Nat}, R n → (Fin n → V) → RelationalPostcondition V R
  | disj : RelationalPostcondition V R → RelationalPostcondition V R →
      RelationalPostcondition V R
  | neg : RelationalPostcondition V R → RelationalPostcondition V R

def RelationalPostcondition.Holds {V : Type v} {R : Nat → Type u} {M : Type w}
    (relations : RelationalInterpretation R M) (state : V → M) :
    RelationalPostcondition V R → Prop
  | .base φ => φ.Holds state
  | .relation r args => relations r (fun i => state (args i))
  | .disj φ ψ => φ.Holds relations state ∨ ψ.Holds relations state
  | .neg φ => ¬ φ.Holds relations state

def CorrectModulo {V : Type v} (S : Signature.{u, v} V) (R : Nat → Type u)
    (A : (relationalLanguage S R).Theory) (s : RelationalProgram S R)
    (φ : RelationalPostcondition V R) : Prop :=
  ∀ (M : Type (max u w)) [Nonempty M] [S.language.Structure M]
    (relations : RelationalInterpretation R M),
    AxiomModel S R A M relations →
      ∀ ρ ∈ relationalExecutions S R s, assumptionsHold S M relations ρ →
        φ.Holds relations (fun x => evaluate S (M := M) (symbolicState S ρ x))

/-- **Verification of uninterpreted programs modulo axioms.** For a finite variable type,
function signature with distinct initial-value constants, relation symbols, and a theory `A`,
the coherent verification predicate has domain the programs `s` for which every complete
execution is both memoizing and early-assuming modulo `A`. Its value on `s` and a Boolean
equality-and-relation postcondition `φ` is `CorrectModulo S R A s.val φ`.

An `A`-model satisfies every sentence in `A`. An execution is feasible modulo `A` precisely
when some nonempty `A`-model satisfies all accumulated equality, disequality, and positive or
negative relational assumptions. Correctness requires every complete execution feasible in
each nonempty `A`-model to satisfy `φ` in its final state. Term equivalence at a prefix means
equality in every nonempty model of `A` and that prefix's assumptions; inconsistent
assumptions give vacuous entailment. All model quantifiers in feasibility, term equivalence,
and correctness use carriers in `Type (max u w)`, a universe containing the language symbols.
By downward Löwenheim–Skolem, this bounded quantification agrees with unrestricted
first-order semantics.

Memoizing requires an assignment that recomputes a term equivalent to a historical term to
have an equivalent term already stored immediately before that assignment. Early assumes
requires every equivalence, introduced by any assume, between a dropped historical term and
another historical term to hold already before the assume. A term is dropped when no variable
stores an equivalent term before the assume. These conditions inspect every prefix of each
complete execution. Relational tests extend the imported program syntax, leaving assignments,
symbolic states, historical terms, and equality feasibility unchanged; assignments have
positive arity, as in the imported syntax. No decision procedure is asserted.

Source: Umang Mathur, P. Madhusudan and Mahesh Viswanathan, *What's Decidable About Program
Verification Modulo Axioms?*, TACAS 2020, pp. 158–177,
https://doi.org/10.1007/978-3-030-45237-7_10; arXiv:1910.10889v2, §§3–4, Definitions 1–2. -/
def_wanted verificationModuloAxioms {V : Type v} [Fintype V]
    (S : Signature.{u, v} V) (R : Nat → Type u) (A : (relationalLanguage S R).Theory) :
    { verifies : {s : RelationalProgram S R // ProgramCoherentModulo.{u, v, w} S R A s} →
        RelationalPostcondition V R → Prop //
      ∀ s φ, verifies s φ ↔ CorrectModulo.{u, v, w} S R A s.val φ }

end UninterpretedPrograms.ModuloAxioms
