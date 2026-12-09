/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Computability.Language

/-!
# Uninterpreted programs, verification, and coherence

The definitions follow Mathur, Madhusudan and Viswanathan, arXiv:1811.00192v4, §§2–3.
-/

@[expose] public section

universe u v w

namespace UninterpretedPrograms

/-- **Algebraic signature with initial-value constants.** An algebraic signature with a
distinct initial-value constant for each variable. -/
structure Signature (V : Type v) where
  language : FirstOrder.Language.{u, u}
  algebraic : language.IsAlgebraic
  initial : V → language.Constants
  initial_injective : Function.Injective initial

abbrev GroundTerm {V : Type v} (S : Signature.{u, v} V) := S.language.Term Empty

inductive Condition (V : Type v) where
  | equal : V → V → Condition V
  | different : V → V → Condition V

def Condition.negate {V : Type v} : Condition V → Condition V
  | .equal x y => .different x y
  | .different x y => .equal x y

inductive Letter {V : Type v} (S : Signature.{u, v} V) where
  | copy : V → V → Letter S
  | apply : ∀ {n : Nat}, V → S.language.Functions (n + 1) →
      (Fin (n + 1) → V) → Letter S
  | assume : Condition V → Letter S

inductive Program {V : Type v} (S : Signature.{u, v} V) where
  | skip : Program S
  | copy : V → V → Program S
  | apply : ∀ {n : Nat}, V → S.language.Functions (n + 1) →
      (Fin (n + 1) → V) → Program S
  | assume : Condition V → Program S
  | seq : Program S → Program S → Program S
  | branch : Condition V → Program S → Program S → Program S
  | loop : Condition V → Program S → Program S

open scoped Computability

def executions {V : Type v} (S : Signature.{u, v} V) :
    Program S → _root_.Language (Letter S)
  | .skip => 1
  | .copy x y => {[.copy x y]}
  | .apply x f args => {[.apply x f args]}
  | .assume c => {[.assume c]}
  | .seq s₁ s₂ => executions S s₁ * executions S s₂
  | .branch c s₁ s₂ =>
      {[.assume c]} * executions S s₁ + {[.assume c.negate]} * executions S s₂
  | .loop c body => ({[.assume c]} * executions S body)∗ * {[.assume c.negate]}

def partialExecutions {V : Type v} (S : Signature.{u, v} V) (s : Program S) :
    Set (List (Letter S)) :=
  {σ | ∃ ρ ∈ executions S s, σ.IsPrefix ρ}

noncomputable def step {V : Type v} (S : Signature.{u, v} V)
    (state : V → GroundTerm S) (letter : Letter S) : V → GroundTerm S := by
  classical
  exact match letter with
    | .copy x y => Function.update state x (state y)
    | .apply x f args => Function.update state x (.func f (fun i => state (args i)))
    | .assume _ => state

noncomputable def computed {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) : V → GroundTerm S :=
  ρ.foldl (step S) (fun x => (S.initial x).term)

def terms {V : Type v} (S : Signature.{u, v} V) (ρ : List (Letter S)) :
    Set (GroundTerm S) :=
  {t | ∃ σ, σ.IsPrefix ρ ∧ ∃ x, computed S σ x = t}

def equalityAssumptions {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) : Set (GroundTerm S × GroundTerm S) :=
  {p | ∃ σ x y, (σ ++ [.assume (.equal x y)]).IsPrefix ρ ∧
    p = (computed S σ x, computed S σ y)}

def disequalityAssumptions {V : Type v} (S : Signature.{u, v} V)
    (ρ : List (Letter S)) : Set (GroundTerm S × GroundTerm S) :=
  {p | ∃ σ x y, (σ ++ [.assume (.different x y)]).IsPrefix ρ ∧
    p = (computed S σ x, computed S σ y)}

def evaluate {V : Type v} (S : Signature.{u, v} V) {M : Type w}
    [S.language.Structure M] (t : GroundTerm S) : M :=
  t.realize Empty.elim

def Feasible {V : Type v} (S : Signature.{u, v} V) (M : Type w)
    [S.language.Structure M] (ρ : List (Letter S)) : Prop :=
  (∀ p ∈ equalityAssumptions S ρ, evaluate S (M := M) p.1 = evaluate S (M := M) p.2) ∧
    (∀ p ∈ disequalityAssumptions S ρ,
      evaluate S (M := M) p.1 ≠ evaluate S (M := M) p.2)

inductive Postcondition (V : Type v) where
  | equal : V → V → Postcondition V
  | disj : Postcondition V → Postcondition V → Postcondition V
  | neg : Postcondition V → Postcondition V

def Postcondition.Holds {V : Type v} {M : Type w} (state : V → M) :
    Postcondition V → Prop
  | .equal x y => state x = state y
  | .disj φ ψ => φ.Holds state ∨ ψ.Holds state
  | .neg φ => ¬ φ.Holds state

def Correct {V : Type v} (S : Signature.{u, v} V) (s : Program S)
    (φ : Postcondition V) : Prop :=
  ∀ (M : Type w) [Nonempty M] [S.language.Structure M],
    ∀ ρ ∈ executions S s, Feasible S M ρ →
      φ.Holds (fun x => evaluate S (M := M) (computed S ρ x))

def NoFeasibleExecution {V : Type v} (S : Signature.{u, v} V) (s : Program S) : Prop :=
  ∀ (M : Type w) [Nonempty M] [S.language.Structure M],
    ∀ ρ ∈ executions S s, ¬ Feasible S M ρ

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

def Postcondition.firstVariable {V : Type v} : Postcondition V → V
  | .equal x _ => x
  | .disj φ _ => φ.firstVariable
  | .neg φ => φ.firstVariable

/-- **Test of an equality postcondition.** Compile a Boolean equality formula by selecting
its success or failure continuation. -/
def testPostcondition {V : Type v} (S : Signature.{u, v} V) :
    Postcondition V → Program S → Program S → Program S
  | .equal x y, yes, no => .branch (.equal x y) yes no
  | .disj φ ψ, yes, no => testPostcondition S φ yes (testPostcondition S ψ yes no)
  | .neg φ, yes, no => testPostcondition S φ no yes

def violationProgram {V : Type v} (S : Signature.{u, v} V) (s : Program S)
    (φ : Postcondition V) : Program S :=
  .seq s (testPostcondition S (.neg φ) .skip
    (.assume (.different φ.firstVariable φ.firstVariable)))

/-- **Uninterpreted programs and their verification problem.** For finitely many variables,
an algebraic signature supplies distinct initial-value constants. Assignments use positive-arity
functions, with direct constant assignments eliminated. The definitions above give the while
syntax, complete execution languages and their prefixes, symbolic terms and historical terms,
pre-assume equality and disequality pairs, feasibility in nonempty data models, equality Boolean
postconditions, and memoizing, early-assume and coherent executions and programs. Correctness
quantifies all feasible complete executions, without a coherence restriction.

Verification reduces to the false postcondition: append a test for the negated postcondition;
the original program is correct exactly when the resulting program has no complete execution
feasible in any data model. Nonempty universes are the standard first-order model convention;
no nonemptiness assumption on the finite variable type is needed, since a postcondition itself
contains a variable. All definitions and the statement are universe-polymorphic.

Source: Umang Mathur, P. Madhusudan and Mahesh Viswanathan, *Decidable verification of
uninterpreted programs*, Proc. ACM Program. Lang. 3 (POPL), 2019,
https://doi.org/10.1145/3290359; arXiv:1811.00192v4, §§2–3. -/
theorem_wanted verificationProblem_falsePostcondition {V : Type v} [Fintype V]
    (S : Signature.{u, v} V) (s : Program S) (φ : Postcondition V) :
    Correct.{u, v, w} S s φ ↔ NoFeasibleExecution.{u, v, w} S (violationProgram S s φ)

end UninterpretedPrograms
