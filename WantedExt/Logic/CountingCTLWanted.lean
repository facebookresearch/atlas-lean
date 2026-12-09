/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.KripkeStructure
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section

namespace Cslib.CCTL

universe u

/-- The five comparisons `<`, `≤`, `=`, `≥`, `>` allowed in a counting constraint. -/
inductive Comparison where
  | lt | le | eq | ge | gt

def Comparison.holds (op : Comparison) (a b : ℤ) : Prop :=
  match op with
  | .lt => a < b
  | .le => a ≤ b
  | .eq => a = b
  | .ge => a ≥ b
  | .gt => a > b

mutual
  /-- Counting CTL formulas over atoms: `φ ::= p | φ ∧ φ | ¬φ | E φ U[C] φ | A φ U[C] φ`, with `p`
an atom and `C` a `Constraint`. -/
  inductive Formula (Atom : Type u) where
    | atom (a : Atom)
    | and (φ ψ : Formula Atom)
    | not (φ : Formula Atom)
    | existsUntil (φ : Formula Atom) (c : Constraint Atom) (ψ : Formula Atom)
    | forallUntil (φ : Formula Atom) (c : Constraint Atom) (ψ : Formula Atom)

  /-- Counting constraints: `Σᵢ aᵢ·♯φᵢ ∼ k` over a finite list of integer coefficients `aᵢ` and
formulas `φᵢ`, with `∼` a `Comparison` and `k` an integer, or the negation or conjunction of
constraints. -/
  inductive Constraint (Atom : Type u) where
    | linear (terms : List (ℤ × Formula Atom)) (op : Comparison) (k : ℤ)
    | not (c : Constraint Atom)
    | and (c d : Constraint Atom)
end

/-- The four coefficient variants, with what each allows for the coefficients (`allows`) and the
constant (`allowsConstant`): `natural`, coefficients and constant `≥ 0` (CCTL); `one`,
coefficients `1` and constant `≥ 0` (CCTL₁); `integer`, any integers (CCTL±); `signedOne`,
coefficients `±1` and any constant (CCTL±1). -/
inductive Coefficients where
  | natural | one | integer | signedOne

def Coefficients.allows (mode : Coefficients) (a : ℤ) : Prop :=
  match mode with
  | .natural => 0 ≤ a
  | .one => a = 1
  | .integer => True
  | .signedOne => a = -1 ∨ a = 1

def Coefficients.allowsConstant (mode : Coefficients) (k : ℤ) : Prop :=
  match mode with
  | .natural | .one => 0 ≤ k
  | .integer | .signedOne => True

mutual
  /-- A formula is in the fragment for `mode` and the Boolean flag `boolean` when every
constraint in it, at any depth and inside counted formulas too, satisfies
`ConstraintInFragment mode boolean`. -/
  inductive InFragment {Atom : Type u} (mode : Coefficients) (boolean : Bool) :
      Formula Atom → Prop where
    | atom (a : Atom) : InFragment mode boolean (.atom a)
    | and {φ ψ : Formula Atom} :
        InFragment mode boolean φ → InFragment mode boolean ψ →
        InFragment mode boolean (.and φ ψ)
    | not {φ : Formula Atom} :
        InFragment mode boolean φ → InFragment mode boolean (.not φ)
    | existsUntil {φ ψ : Formula Atom} {c : Constraint Atom} :
        InFragment mode boolean φ → ConstraintInFragment mode boolean c →
        InFragment mode boolean ψ → InFragment mode boolean (.existsUntil φ c ψ)
    | forallUntil {φ ψ : Formula Atom} {c : Constraint Atom} :
        InFragment mode boolean φ → ConstraintInFragment mode boolean c →
        InFragment mode boolean ψ → InFragment mode boolean (.forallUntil φ c ψ)

  /-- A constraint is in the fragment for `mode` and `boolean` when each atomic constraint's
coefficients satisfy `mode.allows` and its constant `mode.allowsConstant`, every counted
formula is in the fragment, and negations and conjunctions of constraints occur only when
`boolean` is `true`. -/
  inductive ConstraintInFragment {Atom : Type u} (mode : Coefficients) (boolean : Bool) :
      Constraint Atom → Prop where
    | linear {terms : List (ℤ × Formula Atom)} {op : Comparison} {k : ℤ} :
        (∀ term ∈ terms, mode.allows term.1) →
        (∀ term ∈ terms, InFragment mode boolean term.2) →
        mode.allowsConstant k → ConstraintInFragment mode boolean (.linear terms op k)
    | not {c : Constraint Atom} :
        boolean = true → ConstraintInFragment mode boolean c →
        ConstraintInFragment mode boolean (.not c)
    | and {c d : Constraint Atom} :
        boolean = true → ConstraintInFragment mode boolean c →
        ConstraintInFragment mode boolean d → ConstraintInFragment mode boolean (.and c d)
end

/-- Sign and least-significant-first binary digits of a coefficient or constant. -/
def binaryEncoding (k : ℤ) : Bool × List ℕ :=
  (decide (k < 0), Nat.digits 2 k.natAbs)

/-- Number of satisfying positions in the prefix of length `n`, excluding position `n`. -/
noncomputable def prefixCount {State Atom : Type u}
    (sat : State → Formula Atom → Prop) (ρ : ℕ → State) (n : ℕ)
    (φ : Formula Atom) : ℕ := by
  classical
  exact Nat.count (fun j => sat (ρ j) φ) n

/-- Substitute prefix counts into a linear constraint, then evaluate its Boolean structure. -/
noncomputable def Constraint.holds {State Atom : Type u}
    (sat : State → Formula Atom → Prop) (ρ : ℕ → State) (n : ℕ) :
    Constraint Atom → Prop
  | .linear terms op k =>
      op.holds (terms.map (fun term => term.1 * (prefixCount sat ρ n term.2 : ℤ))).sum k
  | .not c => ¬c.holds sat ρ n
  | .and c d => c.holds sat ρ n ∧ d.holds sat ρ n

/-- The constrained until `φ U[C] ψ` on the run `ρ`: there is a position `i` with `ψ` at `i`,
`φ` at every earlier position, and `C` true for the counts over positions `0, …, i − 1` (the
empty prefix when `i = 0`). -/
noncomputable def untilOnRun {State Atom : Type u}
    (sat : State → Formula Atom → Prop) (ρ : ℕ → State)
    (φ : Formula Atom) (c : Constraint Atom) (ψ : Formula Atom) : Prop :=
  ∃ i : ℕ, sat (ρ i) ψ ∧ c.holds sat ρ i ∧ ∀ j, j < i → sat (ρ j) φ

/-- The satisfaction equations at each state `q`: an atom holds at `q` iff it labels `q`; `∧`
and `¬` are Boolean; `E φ U[C] ψ` holds at `q` iff some infinite run from `q` satisfies the
constrained until (`untilOnRun`), and `A φ U[C] ψ` iff every infinite run from `q` does. -/
def SatisfactionLaws {State Atom : Type u} (M : KripkeStructure State Atom)
    (sat : State → Formula Atom → Prop) : Prop :=
  (∀ q a, sat q (.atom a) ↔ CTL.Satisfies M.lts M.label q (CTL.Formula.atom a)) ∧
  (∀ q φ ψ, sat q (.and φ ψ) ↔ sat q φ ∧ sat q ψ) ∧
  (∀ q φ, sat q (.not φ) ↔ ¬sat q φ) ∧
  (∀ q φ c ψ, sat q (.existsUntil φ c ψ) ↔
    ∃ ρ : ℕ → State, ρ 0 = q ∧ M.lts.OmegaRun ρ ∧ untilOnRun sat ρ φ c ψ) ∧
  (∀ q φ c ψ, sat q (.forallUntil φ c ψ) ↔
    ∀ ρ : ℕ → State, ρ 0 = q → M.lts.OmegaRun ρ → untilOnRun sat ρ φ c ψ)

/-- A counting CTL semantics: a satisfaction relation defined from the transitions and the
labelling (initial states unused) that obeys `SatisfactionLaws` on every Kripke structure with
finitely many states and a total transition relation. -/
structure Semantics (Atom : Type u) where
  satisfies : {State : Type u} → LTS State Unit → (State → Atom → Prop) →
    State → Formula Atom → Prop
  laws : ∀ {State : Type u} (M : KripkeStructure State Atom),
    Finite State → CTL.Serial M.lts → SatisfactionLaws M (satisfies M.lts M.label)

/-- The yes-instances of model checking, including the finite total model and fragment domain. -/
def ModelChecking {State Atom : Type u} (sem : Semantics Atom)
    (mode : Coefficients) (boolean : Bool) (M : KripkeStructure State Atom)
    (q : State) (Φ : Formula Atom) : Prop :=
  Finite State ∧ CTL.Serial M.lts ∧ InFragment mode boolean Φ ∧
    sem.satisfies M.lts M.label q Φ

/-- A formula is satisfiable when it is in the fragment for `mode` and `boolean` and a state of
some finite total model satisfies it. -/
def Satisfiable {Atom : Type u} (sem : Semantics Atom)
    (mode : Coefficients) (boolean : Bool) (Φ : Formula Atom) : Prop :=
  ∃ (State : Type u) (M : KripkeStructure State Atom) (q : State),
    ModelChecking sem mode boolean M q Φ

/-- **Counting CTL.** Construct satisfaction for the recursively nested syntax `Formula` and
`Constraint`, obeying `SatisfactionLaws` on finite total Kripke structures. A constrained until
counts positions strictly before its target (including repeated visits); a zero target uses the
empty prefix. Existential and universal modalities quantify over infinite runs from the current
state, and initial states play no role.

`InFragment .natural false` is CCTL; `.one false` is CCTL₁; `.integer false` is CCTL±;
`.signedOne false` is CCTL±1. Setting the Boolean flag to `true` gives each corresponding
CCTL∧ variant, including CCTL∧±1. Integer values have the binary representation `binaryEncoding`.
The associated decision problems are `ModelChecking` and `Satisfiable`.

Source: F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, LMCS 9(1:3), 2013,
Definitions 2.1–2.3, arXiv:1211.4651v4, https://arxiv.org/abs/1211.4651v4 and
https://doi.org/10.2168/LMCS-9(1:3)2013. -/
def_wanted countingCTL (Atom : Type u) : Semantics Atom

end Cslib.CCTL
