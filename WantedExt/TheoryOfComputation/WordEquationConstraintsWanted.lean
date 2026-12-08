/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import CSLibExt.Computability.Automata.NA.EncodedNFA
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.WordEquationConstraintsWanted

open Cslib.AutomatedReasoning.StringConstraints Cslib.Automata

/-- Finite Presburger terms. Numerals and multiplication by a fixed natural number
abbreviate repeated addition; their magnitudes are encoded in binary. -/
inductive LengthTerm (n : ℕ) where
  | var : Fin n → LengthTerm n
  | zero : LengthTerm n
  | one : LengthTerm n
  | numeral : ℕ → LengthTerm n
  | add : LengthTerm n → LengthTerm n → LengthTerm n
  | scale : ℕ → LengthTerm n → LengthTerm n

def LengthTerm.eval {n : ℕ} (v : Fin n → ℕ) : LengthTerm n → ℕ
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .numeral k => k
  | .add s t => s.eval v + t.eval v
  | .scale k t => k * t.eval v

/-- Presburger formulas; a quantifier adds one bound variable at index zero. -/
inductive LengthFormula : ℕ → Type where
  | equal {n : ℕ} : LengthTerm n → LengthTerm n → LengthFormula n
  | le {n : ℕ} : LengthTerm n → LengthTerm n → LengthFormula n
  | falsum {n : ℕ} : LengthFormula n
  | not {n : ℕ} : LengthFormula n → LengthFormula n
  | and {n : ℕ} : LengthFormula n → LengthFormula n → LengthFormula n
  | or {n : ℕ} : LengthFormula n → LengthFormula n → LengthFormula n
  | all {n : ℕ} : LengthFormula (n + 1) → LengthFormula n
  | ex {n : ℕ} : LengthFormula (n + 1) → LengthFormula n

def LengthFormula.Holds : {n : ℕ} → LengthFormula n → (Fin n → ℕ) → Prop
  | _, .equal s t, v => s.eval v = t.eval v
  | _, .le s t, v => s.eval v ≤ t.eval v
  | _, .falsum, _ => False
  | _, .not p, v => ¬ p.Holds v
  | _, .and p q, v => p.Holds v ∧ q.Holds v
  | _, .or p q, v => p.Holds v ∨ q.Holds v
  | _, .all p, v => ∀ k : ℕ, p.Holds (Fin.cases k v)
  | _, .ex p, v => ∃ k : ℕ, p.Holds (Fin.cases k v)

/-- The affine equality `constant + ∑ i, coefficient i * v i = 0`. -/
structure LengthEquality (n : ℕ) where
  constant : ℤ
  coefficient : Fin n → ℤ

def LengthEquality.Holds {n : ℕ} (e : LengthEquality n) (v : Fin n → ℕ) : Prop :=
  e.constant + (List.ofFn fun i => e.coefficient i * (v i : ℤ)).sum = 0

/-- Quantifier-free Boolean combinations of affine equalities, including negation. -/
inductive EqualityFormula (n : ℕ) where
  | atom : LengthEquality n → EqualityFormula n
  | falsum : EqualityFormula n
  | not : EqualityFormula n → EqualityFormula n
  | and : EqualityFormula n → EqualityFormula n → EqualityFormula n
  | or : EqualityFormula n → EqualityFormula n → EqualityFormula n

def EqualityFormula.Holds {n : ℕ} (v : Fin n → ℕ) : EqualityFormula n → Prop
  | .atom e => e.Holds v
  | .falsum => False
  | .not p => ¬ p.Holds v
  | .and p q => p.Holds v ∧ q.Holds v
  | .or p q => p.Holds v ∨ q.Holds v

/-- A length constraint on `n` natural-number variables, in one of three presentations:
a Presburger formula (`LengthFormula n`); a finite system of affine equalities
(`LengthEquality n`), which holds when every one of them holds; or a quantifier-free
Boolean combination of affine equalities (`EqualityFormula n`). -/
inductive LengthConstraint (n : ℕ) where
  | presburger : LengthFormula n → LengthConstraint n
  | system : List (LengthEquality n) → LengthConstraint n
  | boolean : EqualityFormula n → LengthConstraint n

def LengthConstraint.Holds {n : ℕ} (v : Fin n → ℕ) : LengthConstraint n → Prop
  | .presburger p => p.Holds v
  | .system es => ∀ e ∈ es, e.Holds v
  | .boolean p => p.Holds v

/-- An `EncodedNFA` with no ε-moves, together with an explicit list of states that
contains every start state, every accepting state, and the source and target of
every transition. -/
structure ListedNFA (α : Type) where
  states : List ℕ
  automaton : EncodedNFA α
  noEpsilon : automaton.eps = []
  startListed : ∀ s ∈ automaton.start, s ∈ states
  acceptListed : ∀ s ∈ automaton.accept, s ∈ states
  transListed : ∀ e ∈ automaton.trans, e.1.1 ∈ states ∧ e.2 ∈ states

/-- An instance over the constants `Fin m` and the variables `Fin n`: a word equation
whose sides are words over `Fin m ⊕ Fin n`, an optional length constraint on the
lengths of the `n` variables, and an optional family of regular constraints that gives
one listed NFA over `Fin m` for every variable. `none` omits a kind of constraint;
`some` supplies its complete finite syntax. -/
structure ConstraintInstance (m n : ℕ) where
  equation : WordEq (Fin m) (Fin n)
  lengthConstraint : Option (LengthConstraint n)
  regularConstraints : Option (Fin n → ListedNFA (Fin m))

/-- `encodeList encode xs` is `[`, then the encodings `encode x` of the entries of `xs`
separated by commas, then `]`. -/
def encodeList {α : Type} (encode : α → String) (xs : List α) : String :=
  "[" ++ String.intercalate "," (xs.map encode) ++ "]"

/-- Signed binary coefficients, with zero written as `+0`. -/
def encodeInteger (z : ℤ) : String :=
  (if z < 0 then "-" else "+") ++
    (if z = 0 then "0" else
      String.ofList ((Nat.digits 2 z.natAbs).reverse.map fun d => if d = 0 then '0' else '1'))

def LengthTerm.encode {n : ℕ} : LengthTerm n → String
  | .var i => "v" ++ toString i.val ++ ";"
  | .zero => "0"
  | .one => "1"
  | .numeral k => "d" ++ encodeInteger (k : ℤ) ++ ";"
  | .add s t => "a(" ++ s.encode ++ "," ++ t.encode ++ ")"
  | .scale k t => "s(" ++ encodeInteger (k : ℤ) ++ "," ++ t.encode ++ ")"

def LengthFormula.encode : {n : ℕ} → LengthFormula n → String
  | _, .equal s t => "e(" ++ s.encode ++ "," ++ t.encode ++ ")"
  | _, .le s t => "l(" ++ s.encode ++ "," ++ t.encode ++ ")"
  | _, .falsum => "f"
  | _, .not p => "n(" ++ p.encode ++ ")"
  | _, .and p q => "a(" ++ p.encode ++ "," ++ q.encode ++ ")"
  | _, .or p q => "o(" ++ p.encode ++ "," ++ q.encode ++ ")"
  | _, .all p => "u(" ++ p.encode ++ ")"
  | _, .ex p => "x(" ++ p.encode ++ ")"

def LengthEquality.encode {n : ℕ} (e : LengthEquality n) : String :=
  encodeList encodeInteger (e.constant :: List.ofFn e.coefficient)

def EqualityFormula.encode {n : ℕ} : EqualityFormula n → String
  | .atom e => "e" ++ e.encode
  | .falsum => "f"
  | .not p => "n(" ++ p.encode ++ ")"
  | .and p q => "a(" ++ p.encode ++ "," ++ q.encode ++ ")"
  | .or p q => "o(" ++ p.encode ++ "," ++ q.encode ++ ")"

def LengthConstraint.encode {n : ℕ} : LengthConstraint n → String
  | .presburger p => "p" ++ p.encode
  | .system es => "s" ++ encodeList LengthEquality.encode es
  | .boolean p => "b" ++ p.encode

def ListedNFA.encode {m : ℕ} (N : ListedNFA (Fin m)) : String :=
  "(" ++ encodeList toString N.states ++ "," ++
    encodeList toString N.automaton.start ++ "," ++
    encodeList toString N.automaton.accept ++ "," ++
    encodeList (fun e => "(" ++ toString e.1.1 ++ "," ++ toString e.1.2.val ++
      "," ++ toString e.2 ++ ")") N.automaton.trans ++ ")"

def encodeOption {α : Type} (encode : α → String) : Option α → String
  | none => "-"
  | some a => "+" ++ encode a

/-- The full encoding lists alphabet and variable identifiers, both equation sides,
all length syntax and binary coefficients, and every automaton's states and transitions.
Identifiers are decimal; all delimiters and constructor tags are single characters. -/
def ConstraintInstance.encode {m n : ℕ} (I : ConstraintInstance m n) : String :=
  let symbol : Fin m ⊕ Fin n → String :=
    Sum.elim (fun a => "c" ++ toString a.val) (fun x => "v" ++ toString x.val)
  "(" ++ encodeList toString (List.range m) ++ "," ++
    encodeList toString (List.range n) ++ "," ++
    encodeList symbol I.equation.lhs ++ "," ++ encodeList symbol I.equation.rhs ++ "," ++
    encodeOption LengthConstraint.encode I.lengthConstraint ++ "," ++
    encodeOption (fun R => encodeList ListedNFA.encode (List.ofFn R))
      I.regularConstraints ++ ")"

/-- Instance size includes the complete encoding, with no equation-only size measure. -/
def ConstraintInstance.size {m n : ℕ} (I : ConstraintInstance m n) : ℕ :=
  I.encode.length

/-- A specification bundle for the constrained satisfiability problem: the
satisfiability predicate on structured instances, the full instance encoding,
and the instance size measure. -/
structure ConstraintSpec (m n : ℕ) where
  sat : ConstraintInstance m n → Prop
  encode : ConstraintInstance m n → String
  size : ConstraintInstance m n → ℕ

/-- Satisfiability of word equations with length constraints, regular constraints, or
both, together with the full instance encoding and its size.
For `m > 0`, `Fin m` is the nonempty finite constant alphabet and `Fin n` the finite
variable set; their sum keeps the identifiers disjoint. A single substitution into
finite words, including the empty word, must solve the equation and every supplied
constraint. `LengthConstraint` retains all three arithmetic presentations over natural
lengths. `ListedNFA` retains explicit finite automata with no epsilon moves.
The bundled encoding is exactly `ConstraintInstance.encode`, which lists alphabet and
variable identifiers, both equation sides, all length syntax with signed binary
coefficients, and every automaton's states and transitions; the bundled size is exactly
`ConstraintInstance.size`, the length of that encoding.
This specifies a predicate with its encoding and size measure, with no general
decidability or complexity claim.

Sources: A. W. Lin and R. Majumdar, LMCS 17(4:4), 2021, §2,
https://doi.org/10.46298/lmcs-17(4:4)2021 (arXiv:2007.15478v6);
J. D. Day et al., Theory of Computing Systems 68, 2024, Definitions 2–4,
https://doi.org/10.1007/s00224-023-10154-8;
J. D. Day et al., RP 2018, §2, https://doi.org/10.1007/978-3-030-00250-3_2;
L. Ciobanu, DLT 2024, §2, https://doi.org/10.1007/978-3-031-66159-4_1. -/
public def_wanted wordEquationConstraintSatisfiability {m n : ℕ} (hAlphabet : 0 < m) :
    { spec : ConstraintSpec m n //
      (∀ I, spec.sat I ↔ ∃ σ : Fin n → List (Fin m),
        I.equation.Satisfies σ ∧
        (∀ C ∈ I.lengthConstraint, C.Holds (fun x => (σ x).length)) ∧
        (∀ R ∈ I.regularConstraints, ∀ x, σ x ∈ (R x).automaton.language)) ∧
      spec.encode = ConstraintInstance.encode ∧
      spec.size = ConstraintInstance.size ∧
      ∀ I, spec.size I = (spec.encode I).length }

end Cslib.WordEquationConstraintsWanted
