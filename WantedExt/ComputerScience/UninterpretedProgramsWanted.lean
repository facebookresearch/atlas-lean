/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.UninterpretedPrograms
public import CSLibExt.ComputerScience.UninterpretedPrograms

/-!
# Uninterpreted programs, verification, and coherence

Coherence of executions and programs over the model of
`CSLibExt.Computability.UninterpretedPrograms`. `UninterpretedPrograms.Feasible`,
`UninterpretedPrograms.Correct` and `UninterpretedPrograms.NoFeasibleExecution` are defined in
`CSLibExt.ComputerScience.UninterpretedPrograms`, and
`UninterpretedPrograms.verificationProblem_falsePostcondition` is proved there. The definitions
follow Mathur, Madhusudan and Viswanathan, arXiv:1811.00192v4, §§2–3.
-/

@[expose] public section

universe u v

namespace UninterpretedPrograms

/-- **Congruence closure of the equality assumes.** The least equivalence compatible with
every function symbol and containing prior equalities. -/
def Congruent {V : Type v} (S : Signature.{u, v} V) (σ : List (Letter S))
    (t t' : GroundTerm S) : Prop :=
  ∀ R : Setoid (GroundTerm S),
    (∀ (n : Nat) (f : S.language.Functions n) (a b : Fin n → GroundTerm S),
      (∀ i, R (a i) (b i)) → R (.func f a) (.func f b)) →
    (∀ p ∈ equalityAssumptions S σ, R p.1 p.2) → R t t'

inductive Subterm {V : Type v} (S : Signature.{u, v} V) :
    GroundTerm S → GroundTerm S → Prop where
  | refl (t : GroundTerm S) : Subterm S t t
  | argument {n : Nat} (f : S.language.Functions n) (args : Fin n → GroundTerm S)
      (i : Fin n) (t : GroundTerm S) : Subterm S t (args i) → Subterm S t (.func f args)

def SupertermModulo {V : Type v} (S : Signature.{u, v} V) (σ : List (Letter S))
    (t super : GroundTerm S) : Prop :=
  ∃ a b, Congruent S σ t a ∧ Congruent S σ super b ∧ Subterm S a b

def Memoizing {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) : Prop :=
  ∀ (σ : List (Letter S)) (x : V) (n : Nat)
    (f : S.language.Functions (n + 1)) (args : Fin (n + 1) → V),
    (σ ++ [Letter.apply (S := S) x f args]).IsPrefix ρ →
    let t : GroundTerm S := .func f (fun i => computed S σ (args i))
    (∃ t' ∈ terms S σ, Congruent S σ t t') →
      ∃ y, Congruent S σ (computed S σ y) t

def EarlyAssumes {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) : Prop :=
  ∀ (σ : List (Letter S)) (x y : V),
    (σ ++ [Letter.assume (S := S) (.equal x y)]).IsPrefix ρ →
    ∀ t' ∈ terms S σ,
      (SupertermModulo S σ (computed S σ x) t' ∨
        SupertermModulo S σ (computed S σ y) t') →
      ∃ z, Congruent S σ (computed S σ z) t'

def Coherent {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) : Prop :=
  Memoizing S ρ ∧ EarlyAssumes S ρ

def ProgramMemoizing {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ ρ ∈ partialExecutions S s, Memoizing S ρ

def ProgramEarlyAssumes {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ ρ ∈ partialExecutions S s, EarlyAssumes S ρ

def ProgramCoherent {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ ρ ∈ partialExecutions S s, Coherent S ρ

end UninterpretedPrograms
