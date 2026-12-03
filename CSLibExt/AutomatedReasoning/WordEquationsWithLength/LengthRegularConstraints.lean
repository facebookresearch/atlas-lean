/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import CSLibExt.Computability.Automata.NA.EncodedNFA
public import MathlibExt.Computability.Complexity

/-!
# Word equations with length and regular constraints

The same substitution must solve the word equation, realize the chosen length
constraint, and meet every automaton constraint. There is no non-erasing
condition. The three input languages for length constraints are kept separate:
first-order Presburger formulas, systems of linear equalities, and quantifier-free
Boolean combinations of linear equalities.

Source: Lin and Majumdar, [§2](https://arxiv.org/abs/2007.15478v6),
Day et al., [Definitions 2–4](https://doi.org/10.1007/s00224-023-10154-8),
and Ciobanu, [§2](https://arxiv.org/abs/2406.02160v1).
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.WordEquationsWithLength

open Cslib.Automata StringConstraints
open MetaMathlibExt.BitstringEncoding (delimit)

variable {a n : Nat}

/-- A signed affine expression in `n` natural-valued variables. Repeated
indices contribute separately; missing coefficients contribute zero. -/
structure LinearExpr (n : Nat) where
  /-- The constant term. -/
  constant : Int
  /-- The list of variable indices and their integer coefficients. -/
  terms : List (Fin n × Int)

/-- Evaluate the signed expression on a vector of natural numbers, without
truncating negative intermediate values. -/
def LinearExpr.eval (e : LinearExpr n) (x : Fin n → Nat) : Int :=
  e.constant + (e.terms.map fun (i, c) => c * (x i : Int)).sum

/-- Test whether a signed affine expression vanishes. -/
def LinearExpr.Holds (e : LinearExpr n) (x : Fin n → Nat) : Prop := e.eval x = 0

/-- Boolean combinations of affine equalities, with `false`, negation and
conjunction as the primitive propositional connectives. -/
inductive EqualityFormula (n : Nat) where
  | bot
  | atom (e : LinearExpr n)
  | neg (p : EqualityFormula n)
  | and (p q : EqualityFormula n)

/-- Evaluate a quantifier-free Boolean combination of affine equalities. -/
def EqualityFormula.Realize (x : Fin n → Nat) : EqualityFormula n → Prop
  | .bot => False
  | .atom e => e.Holds x
  | .neg p => ¬ p.Realize x
  | .and p q => p.Realize x ∧ q.Realize x

/-- First-order Presburger syntax over natural numbers, with signed affine
atoms stored compactly. A quantifier binds the last variable of its body. -/
inductive Presburger : Nat → Type where
  | bot {m : Nat} : Presburger m
  | equalZero {m : Nat} (e : LinearExpr m) : Presburger m
  | nonpos {m : Nat} (e : LinearExpr m) : Presburger m
  | neg {m : Nat} (p : Presburger m) : Presburger m
  | and {m : Nat} (p q : Presburger m) : Presburger m
  | all {m : Nat} (p : Presburger (m + 1)) : Presburger m
  | ex {m : Nat} (p : Presburger (m + 1)) : Presburger m

/-- Realize a Presburger formula at a natural-number valuation. Bound
variables range over all natural numbers, not merely word lengths in a sample. -/
def Presburger.Realize : {m : Nat} → (Fin m → Nat) → Presburger m → Prop
  | _, _, .bot => False
  | _, x, .equalZero e => e.Holds x
  | _, x, .nonpos e => e.eval x ≤ 0
  | _, x, .neg p => ¬ p.Realize x
  | _, x, .and p q => p.Realize x ∧ q.Realize x
  | _, x, .all p => ∀ j, p.Realize (Fin.snoc x j)
  | _, x, .ex p => ∃ j, p.Realize (Fin.snoc x j)

/-- The three input presentations of a length constraint. -/
inductive LengthConstraint (n : Nat) where
  | presburger (p : Presburger n)
  | system (es : List (LinearExpr n))
  | boolean (p : EqualityFormula n)

/-- Interpret a length constraint at a length vector. The empty system is
true; in a nonempty system, every equality must hold. -/
def LengthConstraint.Realize (x : Fin n → Nat) : LengthConstraint n → Prop
  | .presburger p => p.Realize x
  | .system es => ∀ e ∈ es, e.Holds x
  | .boolean p => p.Realize x

/-- All state indices occurring in an encoded NFA. The stock `states` list
already supplies starts and targets for reachability; here we also include
accepting states and sources, even when they cannot be reached. -/
def nfaStateIndices {α : Type*} (N : EncodedNFA α) : List Nat :=
  N.states ++ (N.accept ++ (N.trans.map (fun e => e.1.1) ++ N.eps.map Prod.fst))

/-- A regular constraint names a variable and an explicitly listed ε-NFA.
Its state list contains all states mentioned by the automaton and can also
record unused states. Setting the ε-move list to empty gives ordinary NFAs. -/
structure RegularConstraint (a n : Nat) where
  /-- The variable whose substituted word is checked. -/
  variableIndex : Fin n
  /-- The complete state list, including any unused states. -/
  states : List Nat
  /-- The initial states, final states, letter transitions, and ε-transitions. -/
  automaton : EncodedNFA (Fin (a + 1))
  /-- Every index occurring in the automaton is declared in `states`. -/
  states_cover : ∀ s ∈ nfaStateIndices automaton, s ∈ states

/-- An instance over `a+1` letters and `n` variables. The optional length
constraint and list of regular constraints can be present independently. -/
structure ConstrainedWordEquation (a n : Nat) where
  /-- The ordinary word equation. -/
  equation : WordEq (Fin (a + 1)) (Fin n)
  /-- No length condition when `none`. -/
  lengthConstraint : Option (LengthConstraint n)
  /-- Each listed automaton constraint must hold. -/
  regularConstraints : List (RegularConstraint a n)

/-- A substitution meets a regular constraint when the word assigned to its
named variable belongs to the automaton's language. -/
def RegularConstraint.SatisfiedBy (r : RegularConstraint a n)
    (σ : Fin n → List (Fin (a + 1))) : Prop :=
  σ r.variableIndex ∈ r.automaton.language

/-- Evaluate a regular constraint by running its encoded automaton on the
substitution's word for the named variable. -/
def RegularConstraint.acceptsB (r : RegularConstraint a n)
    (σ : Fin n → List (Fin (a + 1))) : Bool :=
  r.automaton.acceptsB (σ r.variableIndex)

/-- The executable regular check agrees with language membership for the
same variable, including the empty word. -/
theorem RegularConstraint.acceptsB_iff (r : RegularConstraint a n)
    (σ : Fin n → List (Fin (a + 1))) : r.acceptsB σ = true ↔ r.SatisfiedBy σ :=
  EncodedNFA.acceptsB_iff

/-- A solution must satisfy the equation and both kinds of constraints, all
using the same substitution. An absent condition imposes no restriction. -/
def ConstrainedWordEquation.SatisfiedBy (p : ConstrainedWordEquation a n)
    (σ : Fin n → List (Fin (a + 1))) : Prop :=
  p.equation.Satisfies σ ∧
  (match p.lengthConstraint with
    | none => True
    | some c => c.Realize fun i => (σ i).length) ∧
  ∀ r ∈ p.regularConstraints, r.SatisfiedBy σ

/-- The satisfiability question asks whether any substitution solves the
instance. It is a predicate, not a decision procedure. -/
def ConstrainedWordEquation.Satisfiable (p : ConstrainedWordEquation a n) : Prop :=
  ∃ σ, p.SatisfiedBy σ

/-- With no auxiliary conditions, satisfiability is ordinary word-equation
satisfiability. -/
theorem satisfiable_ordinary (e : WordEq (Fin (a + 1)) (Fin n)) :
    (⟨e, none, []⟩ : ConstrainedWordEquation a n).Satisfiable ↔ ∃ σ, e.Satisfies σ := by
  simp [ConstrainedWordEquation.Satisfiable, ConstrainedWordEquation.SatisfiedBy]

/-- A regular-only instance is satisfiable exactly when a solution of the
word equation meets every regular condition. -/
theorem satisfiable_regular (e : WordEq (Fin (a + 1)) (Fin n))
    (rs : List (RegularConstraint a n)) :
    (⟨e, none, rs⟩ : ConstrainedWordEquation a n).Satisfiable ↔
      ∃ σ, e.Satisfies σ ∧ ∀ r ∈ rs, r.SatisfiedBy σ := by
  simp [ConstrainedWordEquation.Satisfiable, ConstrainedWordEquation.SatisfiedBy]

/-- A length-only instance is satisfiable exactly when some solution realizes
its length condition at the solution's vector of word lengths. -/
theorem satisfiable_length (e : WordEq (Fin (a + 1)) (Fin n)) (c : LengthConstraint n) :
    (⟨e, some c, []⟩ : ConstrainedWordEquation a n).Satisfiable ↔
      ∃ σ, e.Satisfies σ ∧ c.Realize (fun i => (σ i).length) := by
  simp [ConstrainedWordEquation.Satisfiable, ConstrainedWordEquation.SatisfiedBy]

/-! ## Bit representation of a complete input -/

namespace Binary

/-- A natural number with a self-delimiting binary payload. -/
def natField (v : Nat) : List Bool := delimit (Computability.encodeNat v)

/-- Parsing the first binary field yields the original number and all of the remaining bits. -/
theorem read_natField (v : Nat) (tail : List Bool) :
    (MetaMathlibExt.BitstringEncoding.undelimit (natField v ++ tail)).map
        (fun p => (Computability.decodeNat p.1, p.2)) = some (v, tail) := by
  simp [natField]

/-- Encode a list by its length followed by the encodings of its entries.
The element codec determines how each entry ends. -/
def fields {β : Type} (enc : β → List Bool) (xs : List β) : List Bool :=
  natField xs.length ++ xs.flatMap enc

/-- Encode a signed integer by its sign followed by a delimited binary
magnitude. In particular trailing fields do not change the magnitude. -/
def signedField (v : Int) : List Bool := decide (v < 0) :: natField v.natAbs

/-- Encode the constant term and every stored coefficient and variable index. -/
def encodeExpr (e : LinearExpr n) : List Bool :=
  signedField e.constant ++ fields (fun (i, c) => natField i.val ++ signedField c) e.terms

/-- Encode a Boolean combination of linear equations in prefix order. -/
def encodeEquality : EqualityFormula n → List Bool
  | .bot => [false, false]
  | .atom e => [false, true] ++ encodeExpr e
  | .neg f => [true, false] ++ encodeEquality f
  | .and f g => [true, true] ++ (encodeEquality f ++ encodeEquality g)

/-- Encode all tags, binders and atoms of a compact Presburger formula. -/
def encodePresburger : {m : Nat} → Presburger m → List Bool
  | _, .bot => [false, false, false]
  | _, .equalZero e => [false, false, true] ++ encodeExpr e
  | _, .nonpos e => [false, true, false] ++ encodeExpr e
  | _, .neg f => [false, true, true] ++ encodePresburger f
  | _, .and f g => [true, false, false] ++ (encodePresburger f ++ encodePresburger g)
  | _, .all f => [true, false, true] ++ encodePresburger f
  | _, .ex f => [true, true, false] ++ encodePresburger f

/-- Encode the presence and presentation of a length constraint, then its payload. -/
def encodeLength : Option (LengthConstraint n) → List Bool
  | none => [false, false]
  | some (.presburger p) => [false, true] ++ encodePresburger p
  | some (.system es) => [true, false] ++ fields encodeExpr es
  | some (.boolean p) => [true, true] ++ encodeEquality p

/-- Encode the variable and every state and transition list of a regular constraint. -/
def encodeRegular (r : RegularConstraint a n) : List Bool :=
  natField r.variableIndex.val ++
    (fields natField r.states ++
    (fields natField r.automaton.start ++
    (fields natField r.automaton.accept ++
    (fields (fun ((s, l), t) => natField s ++ (natField l.val ++ natField t)) r.automaton.trans ++
      fields (fun (s, t) => natField s ++ natField t) r.automaton.eps))))

/-- Encode a constant or variable by its kind tag and indexed identifier. -/
def encodeSymbol : Fin (a + 1) ⊕ Fin n → List Bool
  | .inl c => false :: natField c.val
  | .inr x => true :: natField x.val

end Binary

open Binary in
/-- The full input uses binary identifiers and signed binary coefficients.
Lists carry their lengths, symbol kinds are tagged, and the arithmetic
syntax uses prefix tags with known arities. The alphabet is explicitly
listed; automata include even the declared states that have no transitions. -/
def ConstrainedWordEquation.encode (p : ConstrainedWordEquation a n) : List Bool :=
  fields natField (List.range (a + 1)) ++
    (natField n ++
    (fields encodeSymbol p.equation.lhs ++
    (fields encodeSymbol p.equation.rhs ++
    (encodeLength p.lengthConstraint ++ fields encodeRegular p.regularConstraints))))

/-- Size is the number of bits of the full encoded instance, not the number
of letters in the word equation or the value of its largest coefficient. -/
def ConstrainedWordEquation.inputSize (p : ConstrainedWordEquation a n) : Nat := p.encode.length

end Cslib.AutomatedReasoning.WordEquationsWithLength
