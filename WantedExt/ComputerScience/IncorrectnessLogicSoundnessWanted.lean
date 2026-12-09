/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Operations

/-!
# Soundness of incorrectness logic

Assertions are arbitrary sets of states. Validity is under-approximate reachability,
and derivability is the independent proof system of O'Hearn's incorrectness logic.
-/

@[expose] public section

namespace IncorrectnessLogic

/-- States assign a value to each variable. -/
abbrev State (Var Val : Type*) := Var → Val

/-- An assertion is an arbitrary set of states; assertions need not have finite support
or be syntactically expressible. -/
abbrev Assertion (Var Val : Type*) := Set (State Var Val)

/-- Updating one component of a state. -/
noncomputable def update {Var Val : Type*} (σ : State Var Val) (x : Var) (v : Val) :
    State Var Val := by
  classical
  exact Function.update σ x v

/-- Pure expressions with arbitrary finite-arity value operations, including constants
as operations of arity zero. -/
inductive Expr (Var Val : Type*) where
  | var (x : Var)
  | app (n : ℕ) (f : (Fin n → Val) → Val) (args : Fin n → Expr Var Val)

/-- Evaluation of a pure expression. -/
def Expr.eval {Var Val : Type*} : Expr Var Val → State Var Val → Val
  | .var x, σ => σ x
  | .app _ f args, σ => f (fun i => (args i).eval σ)

/-- The variables occurring in an expression. -/
def Expr.freeVars {Var Val : Type*} : Expr Var Val → Set Var
  | .var x => {x}
  | .app _ _ args => {x | ∃ i, x ∈ (args i).freeVars}

/-- Renaming all variables occurring in an expression. -/
def Expr.rename {Var Val : Type*} (ρ : Var → Var) : Expr Var Val → Expr Var Val
  | .var x => .var (ρ x)
  | .app n f args => .app n f (fun i => (args i).rename ρ)

/-- A pure Boolean test on a finite tuple of expressions. -/
structure Test (Var Val : Type*) where
  arity : ℕ
  args : Fin arity → Expr Var Val
  predicate : (Fin arity → Val) → Bool

/-- Evaluation of a Boolean test. -/
def Test.eval {Var Val : Type*} (B : Test Var Val) (σ : State Var Val) : Bool :=
  B.predicate (fun i => (B.args i).eval σ)

/-- The variables occurring in a test. -/
def Test.freeVars {Var Val : Type*} (B : Test Var Val) : Set Var :=
  {x | ∃ i, x ∈ (B.args i).freeVars}

/-- Renaming the variables occurring in a test. -/
def Test.rename {Var Val : Type*} (ρ : Var → Var) (B : Test Var Val) : Test Var Val :=
  { B with args := fun i => (B.args i).rename ρ }

/-- Commands of incorrectness logic: `skip`, `error`, `assume B` for a test `B`,
assignment `assign x e`, nondeterministic assignment `nondet x`, local blocks `localVar x C`,
sequencing `seq C D`, choice `choice C D` and iteration `star C`; `localVar` binds its variable
in its body. -/
inductive Command (Var Val : Type*) where
  | skip
  | error
  | assume (B : Test Var Val)
  | assign (x : Var) (e : Expr Var Val)
  | nondet (x : Var)
  | localVar (x : Var) (body : Command Var Val)
  | seq (first second : Command Var Val)
  | choice (left right : Command Var Val)
  | star (body : Command Var Val)

/-- Free command variables include assignment targets and exclude locally bound names. -/
def Command.freeVars {Var Val : Type*} : Command Var Val → Set Var
  | .skip | .error => ∅
  | .assume B => B.freeVars
  | .assign x e => {x} ∪ e.freeVars
  | .nondet x => {x}
  | .localVar x C => C.freeVars \ {x}
  | .seq C D | .choice C D => C.freeVars ∪ D.freeVars
  | .star C => C.freeVars

/-- Variables a command can modify outside its local blocks. -/
def Command.assigned {Var Val : Type*} : Command Var Val → Set Var
  | .skip | .error | .assume _ => ∅
  | .assign x _ | .nondet x => {x}
  | .localVar x C => C.assigned \ {x}
  | .seq C D | .choice C D => C.assigned ∪ D.assigned
  | .star C => C.assigned

/-- Uniform renaming, including bound names. -/
def Command.rename {Var Val : Type*} (ρ : Var → Var) : Command Var Val → Command Var Val
  | .skip => .skip
  | .error => .error
  | .assume B => .assume (B.rename ρ)
  | .assign x e => .assign (ρ x) (e.rename ρ)
  | .nondet x => .nondet (ρ x)
  | .localVar x C => .localVar (ρ x) (C.rename ρ)
  | .seq C D => .seq (C.rename ρ) (D.rename ρ)
  | .choice C D => .choice (C.rename ρ) (D.rename ρ)
  | .star C => .star (C.rename ρ)

/-- The transposition exchanging two variable names. -/
noncomputable def swap {Var : Type*} (x y : Var) : Var → Var := by
  classical
  exact (Equiv.swap x y).toFun

/-- Normal and error termination. -/
inductive Outcome where
  | ok
  | er

/-- A pair of state relations, indexed by termination outcome. -/
abbrev Semantics (Var Val : Type*) := Outcome → State Var Val → State Var Val → Prop

/-- The semantics of `skip`, also the zeroth power of a command. -/
def unitSemantics {Var Val : Type*} : Semantics Var Val :=
  fun ε σ τ => ε = .ok ∧ τ = σ

/-- Relational sequencing, with immediate errors of the first command propagated. -/
def sequence {Var Val : Type*} (R S : Semantics Var Val) : Semantics Var Val :=
  fun ε σ τ => (∃ μ, R .ok σ μ ∧ S ε μ τ) ∨ (ε = .er ∧ R .er σ τ)

/-- Finite powers: power zero is `skip`, and power `n + 1` is `C; C^n`. -/
def power {Var Val : Type*} (R : Semantics Var Val) : ℕ → Semantics Var Val
  | 0 => unitSemantics
  | n + 1 => sequence R (power R n)

/-- Normal/error relational denotation. A local block restores the same value at
both endpoints of an underlying execution; iteration is the union of finite powers. -/
noncomputable def Command.denote {Var Val : Type*} : Command Var Val → Semantics Var Val
  | .skip => unitSemantics
  | .error => fun ε σ τ => ε = .er ∧ τ = σ
  | .assume B => fun ε σ τ => ε = .ok ∧ τ = σ ∧ B.eval σ = true
  | .assign x e => fun ε σ τ => ε = .ok ∧ τ = update σ x (e.eval σ)
  | .nondet x => fun ε σ τ => ε = .ok ∧ ∃ v, τ = update σ x v
  | .localVar x C => fun ε σ τ =>
      ∃ σ₀ τ₀ v, C.denote ε σ₀ τ₀ ∧ σ = update σ₀ x v ∧ τ = update τ₀ x v
  | .seq C D => sequence C.denote D.denote
  | .choice C D => fun ε σ τ => C.denote ε σ τ ∨ D.denote ε σ τ
  | .star C => fun ε σ τ => ∃ n, power C.denote n ε σ τ

/-- Semantic freshness: changing the variable leaves assertion membership invariant.
A variable is free in an assertion exactly when this predicate fails. -/
def Fresh {Var Val : Type*} (p : Assertion Var Val) (x : Var) : Prop :=
  ∀ (σ : State Var Val) (v : Val), update σ x v ∈ p ↔ σ ∈ p

/-- Assertion substitution is the preimage under evaluation followed by state update. -/
noncomputable def substitute {Var Val : Type*} (p : Assertion Var Val) (x : Var)
    (e : Expr Var Val) : Assertion Var Val :=
  (fun σ => update σ x (e.eval σ)) ⁻¹' p

/-- Existential assertion quantification over one state component. -/
def existsVar {Var Val : Type*} (x : Var) (p : Assertion Var Val) : Assertion Var Val :=
  {σ | ∃ v, update σ x v ∈ p}

/-- The deterministic assignment postcondition `∃ y, p[y/x] ∧ x = e[y/x]`.
Its axiom requires the old-value name `y` to be distinct from `x` and fresh in `p` and `e`. -/
noncomputable def assignmentPost {Var Val : Type*} (p : Assertion Var Val) (x y : Var)
    (e : Expr Var Val) : Assertion Var Val :=
  existsVar y (substitute p x (.var y) ∩ {σ | σ x = e.eval (update σ x (σ y))})

/-- A true incorrectness triple: every post-state has a pre-state execution witness. -/
def Valid {Var Val : Type*} (p : Assertion Var Val) (C : Command Var Val)
    (ε : Outcome) (q : Assertion Var Val) : Prop :=
  ∀ τ ∈ q, ∃ σ ∈ p, C.denote ε σ τ

/-- Derivability of incorrectness triples `[p] C [ε: q]`: the least relation closed under
the axioms and inference rules of incorrectness logic listed below (empty postcondition,
consequence, disjunction, the axioms for `skip`, `error`, `assume`, assignment and
nondeterministic assignment, both sequencing rules, both choice rules, the three iteration
rules, constancy, local variables and the two substitution rules), defined without reference
to semantic validity. -/
inductive Derivable {Var Val : Type*} :
    Assertion Var Val → Command Var Val → Outcome → Assertion Var Val → Prop where
  | empty (p : Assertion Var Val) (C : Command Var Val) (ε : Outcome) :
      Derivable p C ε ∅
  | consequence {p p' q q' : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p C ε q → p ⊆ p' → q' ⊆ q → Derivable p' C ε q'
  | disjunction {p₁ p₂ q₁ q₂ : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p₁ C ε q₁ → Derivable p₂ C ε q₂ →
        Derivable (p₁ ∪ p₂) C ε (q₁ ∪ q₂)
  | skipOk (p : Assertion Var Val) : Derivable p .skip .ok p
  | skipEr (p : Assertion Var Val) : Derivable p .skip .er ∅
  | errorOk (p : Assertion Var Val) : Derivable p .error .ok ∅
  | errorEr (p : Assertion Var Val) : Derivable p .error .er p
  | assumeOk (p : Assertion Var Val) (B : Test Var Val) :
      Derivable p (.assume B) .ok (p ∩ {σ | B.eval σ = true})
  | assumeEr (p : Assertion Var Val) (B : Test Var Val) :
      Derivable p (.assume B) .er ∅
  | seqEr {p r : Assertion Var Val} {C D : Command Var Val} :
      Derivable p C .er r → Derivable p (.seq C D) .er r
  | seq {p q r : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p C .ok q → Derivable q D ε r → Derivable p (.seq C D) ε r
  | choiceLeft {p q : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p C ε q → Derivable p (.choice C D) ε q
  | choiceRight {p q : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p D ε q → Derivable p (.choice C D) ε q
  | starZero (p : Assertion Var Val) (C : Command Var Val) :
      Derivable p (.star C) .ok p
  | starStep {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p (.seq (.star C) C) ε q → Derivable p (.star C) ε q
  | starFamily (p : ℕ → Assertion Var Val) (C : Command Var Val) :
      (∀ n, Derivable (p n) C .ok (p (n + 1))) →
        Derivable (p 0) (.star C) .ok {σ | ∃ n, σ ∈ p n}
  | assignOk (p : Assertion Var Val) (x y : Var) (e : Expr Var Val) :
      y ≠ x → Fresh p y → y ∉ e.freeVars →
        Derivable p (.assign x e) .ok (assignmentPost p x y e)
  | assignEr (p : Assertion Var Val) (x : Var) (e : Expr Var Val) :
      Derivable p (.assign x e) .er ∅
  | nondetOk (p : Assertion Var Val) (x : Var) :
      Derivable p (.nondet x) .ok (existsVar x p)
  | nondetEr (p : Assertion Var Val) (x : Var) : Derivable p (.nondet x) .er ∅
  | constancy {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (f : Assertion Var Val) :
      Derivable p C ε q → (∀ x ∈ C.assigned, Fresh f x) →
        Derivable (p ∩ f) C ε (q ∩ f)
  | localVar {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x y : Var) :
      Fresh p y → y ∉ C.freeVars → Derivable p (C.rename (swap x y)) ε q →
        Derivable p (.localVar x C) ε (existsVar y q)
  | substituteExpr {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x : Var) (e : Expr Var Val) :
      Derivable p C ε q → x ∉ C.freeVars →
      (∀ y ∈ e.freeVars, y ∉ C.freeVars) →
        Derivable (substitute p x e) C ε (substitute q x e)
  | substituteVar {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x y : Var) :
      Derivable p C ε q → Fresh p y → y ∉ C.freeVars → Fresh q y →
        Derivable (substitute p x (.var y)) (C.rename (swap x y)) ε
          (substitute q x (.var y))

/-- **Soundness of incorrectness logic.** Every triple derivable using all the axioms
and rules in `Derivable` is true for the independent normal/error relations `Command.denote`:
every state in its postcondition is reachable, with the indicated outcome, from some state
in its precondition. Assertions are arbitrary subsets of `Var → Val`; both outcomes and all
command constructs, including local blocks and finite iteration, are covered.

The fresh old-value variable in deterministic assignment is distinct from the assigned
variable. Free-variable renaming uses a transposition of names, including local binders.
Expression substitution uses the side condition that its variables and the substituted
variable are absent from the command's free variables.

P. W. O'Hearn, "Incorrectness logic", *Proceedings of the ACM on Programming Languages*
4(POPL), Article 10 (2020), Figures 2–4, Definitions 1 and 4, Lemma 3 and Theorem 5.
DOI: 10.1145/3371078. -/
theorem_wanted derivable_sound {Var Val : Type*} (p : Assertion Var Val)
    (C : Command Var Val) (ε : Outcome) (q : Assertion Var Val)
    (h : Derivable p C ε q) : Valid p C ε q

end IncorrectnessLogic
