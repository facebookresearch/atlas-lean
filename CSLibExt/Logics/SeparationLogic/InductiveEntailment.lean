/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Entailment for separation logic with inductive definitions

This file defines the syntax, unfoldings, heap semantics, and the progress, connectivity, and
establishment conditions for separation logic with systems of inductive definitions.

## References

* Mnacho Echenim, Radu Iosif, and Nicolas Peltier, *Unifying Decidable Entailments in
  Separation Logic with Inductive Definitions*, CADE 28 (2021), report version
  [arXiv:2012.14361v2](https://arxiv.org/abs/2012.14361v2), Section 2 (with Definitions 1
  and 3) and Definition 4.
-/

@[expose] public section

namespace Cslib.SeparationLogic.InductiveEntailment

/-- Variables are drawn from a countably infinite set. -/
abbrev Variable := Nat

/-- A predicate symbol together with its fixed arity. -/
structure PredicateSymbol where
  /-- A name distinguishing the symbol from other symbols of the same arity. -/
  name : Nat
  /-- The number of arguments accepted by the predicate. -/
  arity : Nat
  deriving DecidableEq, Repr

/-- A term is either a variable or the special constant `⊥`, represented by `none`. -/
abbrev Term := Option Variable

/-- Atoms of separation logic with inductively defined predicates. -/
inductive Atom where
  /-- Equality of two variables. -/
  | eq (left right : Variable)
  /-- Disequality of two variables. -/
  | neq (left right : Variable)
  /-- A one-cell heap whose record has the given fields. -/
  | pointsTo (source : Variable) (targets : List Term)
  /-- An application of an inductively defined predicate. -/
  | pred (symbol : PredicateSymbol) (arguments : List Variable)
  deriving DecidableEq, Repr

/-- Formulas of separation logic. -/
inductive Formula where
  /-- An atomic formula. -/
  | atom (value : Atom)
  /-- Separating conjunction. -/
  | sep (left right : Formula)
  /-- Disjunction. -/
  | disj (left right : Formula)
  /-- Existential quantification over a variable. -/
  | exists_ (bound : Variable) (body : Formula)
  deriving DecidableEq, Repr

namespace Term

/-- Variables occurring in a term. -/
def vars : Term → List Variable
  | none => []
  | some x => [x]

/-- Apply a variable substitution to a term, leaving `⊥` fixed. -/
def substitute (σ : Variable → Variable) : Term → Term
  | none => none
  | some x => some (σ x)

end Term

namespace Atom

/-- Variables occurring in an atom. -/
def vars : Atom → List Variable
  | .eq x y => [x, y]
  | .neq x y => [x, y]
  | .pointsTo x targets => x :: targets.flatMap Term.vars
  | .pred _ arguments => arguments

/-- Predicate symbols occurring in an atom. -/
def predicates : Atom → List PredicateSymbol
  | .pred symbol _ => [symbol]
  | _ => []

/-- Apply a variable substitution to an atom. -/
def substitute (σ : Variable → Variable) : Atom → Atom
  | .eq x y => .eq (σ x) (σ y)
  | .neq x y => .neq (σ x) (σ y)
  | .pointsTo x targets => .pointsTo (σ x) (targets.map (Term.substitute σ))
  | .pred symbol arguments => .pred symbol (arguments.map σ)

/-- Whether an atom is a points-to atom. -/
def IsPointsTo : Atom → Prop
  | .pointsTo _ _ => True
  | _ => False

/-- Whether an atom is a predicate atom. -/
def IsPredicate : Atom → Prop
  | .pred _ _ => True
  | _ => False

/-- An atom is well formed for record size `κ` when points-to records and predicate applications
have the declared numbers of arguments. -/
def WellFormed (κ : Nat) : Atom → Prop
  | .pointsTo _ targets => targets.length = κ
  | .pred symbol arguments => arguments.length = symbol.arity
  | _ => True

/-- Characterization of well-formed points-to atoms. -/
theorem wellFormed_pointsTo_iff {κ : Nat} {source : Variable} {targets : List Term} :
    (Atom.pointsTo source targets).WellFormed κ ↔ targets.length = κ := Iff.rfl

/-- Characterization of well-formed predicate atoms. -/
theorem wellFormed_pred_iff {κ : Nat} {symbol : PredicateSymbol}
    {arguments : List Variable} :
    (Atom.pred symbol arguments).WellFormed κ ↔ arguments.length = symbol.arity := Iff.rfl

end Atom

namespace Formula

/-- Free variables of a formula. -/
def freeVariables : Formula → List Variable
  | .atom value => value.vars
  | .sep left right | .disj left right => (left.freeVariables ++ right.freeVariables).eraseDups
  | .exists_ bound body => body.freeVariables.filter fun x => x ≠ bound

/-- Predicate symbols occurring in a formula. -/
def predicates : Formula → List PredicateSymbol
  | .atom value => value.predicates
  | .sep left right | .disj left right => (left.predicates ++ right.predicates).eraseDups
  | .exists_ _ body => body.predicates

/-- A formula is quantifier-free when it contains no existential quantifier. -/
def QuantifierFree : Formula → Prop
  | .atom _ => True
  | .sep left right | .disj left right => left.QuantifierFree ∧ right.QuantifierFree
  | .exists_ _ _ => False

/-- A formula is well formed for record size `κ` when all of its atoms are well formed. -/
def WellFormed (κ : Nat) : Formula → Prop
  | .atom value => value.WellFormed κ
  | .sep left right | .disj left right => left.WellFormed κ ∧ right.WellFormed κ
  | .exists_ _ body => body.WellFormed κ

end Formula

/-- A symbolic heap consists of existentially bound variables and a separating conjunction of
atoms. -/
structure SymbolicHeap where
  /-- Variables existentially bound around the separating conjunction. -/
  bound : List Variable
  /-- Atoms joined by separating conjunction. -/
  atoms : List Atom
  deriving DecidableEq, Repr

namespace SymbolicHeap

/-- All variables, bound or free, occurring in a symbolic heap. -/
def vars (heap : SymbolicHeap) : List Variable :=
  (heap.bound ++ heap.atoms.flatMap Atom.vars).eraseDups

/-- A symbolic heap is predicate-less when none of its atoms is a predicate application. -/
def PredicateLess (heap : SymbolicHeap) : Prop :=
  ∀ atom ∈ heap.atoms, ¬atom.IsPredicate

/-- Two variables are equated when the reflexive-transitive closure of the equality atoms in a
symbolic heap relates them. Equality atoms are read in either orientation, reflecting the symmetry
of equality in Definition 1. -/
def Equated (heap : SymbolicHeap) (x y : Variable) : Prop :=
  Relation.ReflTransGen
    (fun x y => .eq x y ∈ heap.atoms ∨ .eq y x ∈ heap.atoms) x y

/-- A variable is allocated by a symbolic heap when it is equated, possibly by a chain of equality
atoms, to the source of a points-to atom. -/
def Allocates (heap : SymbolicHeap) (x : Variable) : Prop :=
  ∃ y targets, .pointsTo y targets ∈ heap.atoms ∧ heap.Equated x y

end SymbolicHeap

/-- A rule of a system of inductive definitions. Variables in the body but not in `parameters` are
its implicit existential variables. -/
structure Rule where
  /-- Predicate symbol defined by this rule. -/
  symbol : PredicateSymbol
  /-- Pairwise distinct formal parameters of the rule head. -/
  parameters : List Variable
  /-- Quantifier-free symbolic-heap body of the rule. -/
  body : List Atom
  deriving DecidableEq, Repr

namespace Rule

/-- Variables occurring in a rule body but not among its formal parameters. -/
def existentialVariables (rule : Rule) : List Variable :=
  (rule.body.flatMap Atom.vars).eraseDups.filter fun x => x ∉ rule.parameters

/-- Predicate symbols occurring in a rule body. -/
def predicates (rule : Rule) : List PredicateSymbol :=
  (rule.body.flatMap Atom.predicates).eraseDups

/-- A rule is well formed for record size `κ` when its parameters match its head arity, are
pairwise distinct, and all atoms in its body are well formed. -/
def WellFormed (κ : Nat) (rule : Rule) : Prop :=
  rule.parameters.length = rule.symbol.arity ∧ rule.parameters.Nodup ∧
    ∀ atom ∈ rule.body, atom.WellFormed κ

/-- Characterization of well-formed rules. -/
theorem wellFormed_iff {κ : Nat} {rule : Rule} :
    rule.WellFormed κ ↔
      rule.parameters.length = rule.symbol.arity ∧ rule.parameters.Nodup ∧
        ∀ atom ∈ rule.body, atom.WellFormed κ := Iff.rfl

/-- `Instantiates rule arguments existing introduced replacement` means that `replacement` is a
capture-avoiding instance of `rule.body`: parameters are replaced by `arguments`, while the
existential variables are renamed to fresh, pairwise distinct variables `introduced`. -/
def Instantiates (rule : Rule) (arguments existing introduced : List Variable)
    (replacement : List Atom) : Prop :=
  ∃ σ : Variable → Variable,
    List.Forall₂ (fun parameter argument => σ parameter = argument) rule.parameters arguments ∧
      introduced = rule.existentialVariables.map σ ∧
      introduced.Nodup ∧
      (∀ x ∈ introduced, x ∉ existing) ∧
      replacement = rule.body.map (Atom.substitute σ)

/-- The progressing shape of a rule, exposing its unique points-to record. -/
def ProgressingWith (κ : Nat) (rule : Rule) (targets : List Term) : Prop :=
  ∃ first rest before after,
    rule.parameters = first :: rest ∧
      rule.body = before ++ (.pointsTo first targets :: after) ∧
      targets.length = κ ∧
      ∀ atom ∈ before ++ after, ¬atom.IsPointsTo

/-- Characterization of a progressing rule with a specified points-to record. -/
theorem progressingWith_iff {κ : Nat} {rule : Rule} {targets : List Term} :
    rule.ProgressingWith κ targets ↔
      ∃ first rest before after,
        rule.parameters = first :: rest ∧
          rule.body = before ++ (.pointsTo first targets :: after) ∧
          targets.length = κ ∧
          ∀ atom ∈ before ++ after, ¬atom.IsPointsTo := Iff.rfl

/-- A rule is progressing when it allocates exactly the first parameter of its head and has no
other points-to atom. -/
def Progressing (κ : Nat) (rule : Rule) : Prop :=
  ∃ targets, rule.ProgressingWith κ targets

/-- Characterization of progressing rules. -/
theorem progressing_iff {κ : Nat} {rule : Rule} :
    rule.Progressing κ ↔ ∃ targets, rule.ProgressingWith κ targets := Iff.rfl

/-- A rule is connected when it is progressing and the first argument of every predicate atom is
a field of the unique points-to atom. -/
def Connected (κ : Nat) (rule : Rule) : Prop :=
  ∃ targets,
    rule.ProgressingWith κ targets ∧
      ∀ symbol arguments,
        .pred symbol arguments ∈ rule.body →
          ∃ first rest, arguments = first :: rest ∧ some first ∈ targets

/-- Characterization of connected rules. -/
theorem connected_iff {κ : Nat} {rule : Rule} :
    rule.Connected κ ↔
      ∃ targets,
        rule.ProgressingWith κ targets ∧
          ∀ symbol arguments,
            .pred symbol arguments ∈ rule.body →
              ∃ first rest, arguments = first :: rest ∧ some first ∈ targets := Iff.rfl

end Rule

/-- A finite system of inductive definitions. -/
structure SID where
  /-- The finite list of rules in the system. -/
  rules : List Rule
  deriving DecidableEq, Repr

namespace SID

/-- A system is well formed for record size `κ` when all of its rules are well formed. -/
def WellFormed (κ : Nat) (sid : SID) : Prop :=
  ∀ rule ∈ sid.rules, rule.WellFormed κ

/-- One predicate directly depends on another when a rule for the first contains an application of
the second. -/
def DirectlyDepends (sid : SID) (left right : PredicateSymbol) : Prop :=
  ∃ rule ∈ sid.rules, rule.symbol = left ∧ right ∈ rule.predicates

/-- Predicate dependency is the reflexive-transitive closure of direct dependency. -/
def Depends (sid : SID) (left right : PredicateSymbol) : Prop :=
  Relation.ReflTransGen sid.DirectlyDepends left right

/-- A predicate is relevant to a formula when a predicate occurring in the formula depends on it. -/
def RelevantTo (sid : SID) (formula : Formula) (symbol : PredicateSymbol) : Prop :=
  ∃ root ∈ formula.predicates, sid.Depends root symbol

/-- One unfolding step replaces a predicate atom by an instance of a matching rule body. The
freshly renamed existential variables are recorded in `bound`; Section 2 leaves them free in the
unfolded body, and this explicit bookkeeping does not change `Established`. -/
def UnfoldStep (sid : SID) (heap next : SymbolicHeap) : Prop :=
  ∃ before after symbol arguments rule replacement introduced,
    heap.atoms = before ++ (.pred symbol arguments :: after) ∧
      rule ∈ sid.rules ∧
      rule.symbol = symbol ∧
      rule.Instantiates arguments heap.vars introduced replacement ∧
      next.atoms = before ++ replacement ++ after ∧
      next.bound = introduced ++ heap.bound

/-- An unfolding is the result of finitely many unfolding steps. -/
def Unfolding (sid : SID) (heap next : SymbolicHeap) : Prop :=
  Relation.ReflTransGen sid.UnfoldStep heap next

/-- A rule is established when every one of its existential variables is allocated in every
predicate-less unfolding of its body. -/
def Established (sid : SID) (rule : Rule) : Prop :=
  let start : SymbolicHeap :=
    { bound := rule.existentialVariables
      atoms := rule.body }
  ∀ x ∈ rule.existentialVariables, ∀ unfolded,
    sid.Unfolding start unfolded → unfolded.PredicateLess → unfolded.Allocates x

/-- Every rule relevant to a formula is progressing. -/
def ProgressingFor (κ : Nat) (sid : SID) (formula : Formula) : Prop :=
  ∀ rule ∈ sid.rules, sid.RelevantTo formula rule.symbol → rule.Progressing κ

/-- Every rule relevant to a formula is connected. -/
def ConnectedFor (κ : Nat) (sid : SID) (formula : Formula) : Prop :=
  ∀ rule ∈ sid.rules, sid.RelevantTo formula rule.symbol → rule.Connected κ

/-- Every rule relevant to a formula is established. -/
def EstablishedFor (sid : SID) (formula : Formula) : Prop :=
  ∀ rule ∈ sid.rules, sid.RelevantTo formula rule.symbol → sid.Established rule

end SID

/-- A store is a partial map from variables to locations. -/
abbrev Store (Location : Type*) := Variable → Option Location

/-- A heap is a partial map from locations to records of locations; `Heap.Valid` fixes their
length `κ`. -/
abbrev Heap (Location : Type*) := Location → Option (List Location)

namespace Store

/-- A store is valid when no variable is mapped to the distinguished bottom location. -/
def Valid {Location : Type*} (bottom : Location) (store : Store Location) : Prop :=
  ∀ x location, store x = some location → location ≠ bottom

end Store

namespace Heap

/-- The empty heap is undefined at every location. -/
def IsEmpty {Location : Type*} (heap : Heap Location) : Prop :=
  ∀ location, heap location = none

/-- Two heaps are disjoint when their domains are disjoint. -/
def Disjoint {Location : Type*} (left right : Heap Location) : Prop :=
  ∀ location, left location = none ∨ right location = none

/-- Union of heaps, taking the left value whenever it is defined. -/
def union {Location : Type*} (left right : Heap Location) : Heap Location := fun location =>
  match left location with
  | some record => some record
  | none => right location

/-- A heap is valid for record size `κ` and bottom location `bottom` when it has finite domain,
contains records of length `κ`, and does not allocate `bottom`. -/
def Valid {Location : Type*} (κ : Nat) (bottom : Location) (heap : Heap Location) : Prop :=
  Set.Finite {location | heap location ≠ none} ∧
    heap bottom = none ∧
    ∀ location record, heap location = some record → record.length = κ

end Heap

namespace Term

/-- Evaluate a term in a store, interpreting `none` as the special bottom location. -/
def evaluate {Location : Type*} (bottom : Location) (store : Store Location) :
    Term → Option Location
  | none => some bottom
  | some x => store x

end Term

universe u

mutual

/-- Satisfaction of an atom is the least relation generated by the source's semantic clauses. -/
inductive SatisfiesAtom (sid : SID) (κ : Nat) {Location : Type u}
    (bottom : Location) : Store Location → Heap Location → Atom → Prop where
  /-- Equality holds in the empty heap when both variables denote the same location. -/
  | eq {store heap x y location}
      (empty : heap.IsEmpty) (left : store x = some location) (right : store y = some location) :
      SatisfiesAtom sid κ bottom store heap (.eq x y)
  /-- Disequality holds in the empty heap when the variables denote distinct locations. -/
  | neq {store heap x y left right}
      (empty : heap.IsEmpty) (leftValue : store x = some left) (rightValue : store y = some right)
      (distinct : left ≠ right) :
      SatisfiesAtom sid κ bottom store heap (.neq x y)
  /-- A points-to atom holds in exactly the one-cell heap described by the atom. -/
  | pointsTo {store heap x terms location values}
      (recordSize : terms.length = κ)
      (source : store x = some location)
      (fields : List.Forall₂ (fun term value => term.evaluate bottom store = some value)
        terms values)
      (cell : heap location = some values)
      (onlyCell : ∀ other, other ≠ location → heap other = none) :
      SatisfiesAtom sid κ bottom store heap (.pointsTo x terms)
  /-- A predicate atom holds when a matching rule body holds under a store agreeing on all head
  parameters. -/
  | predicate {store heap symbol arguments rule bodyStore}
      (ruleMember : rule ∈ sid.rules)
      (head : rule.symbol = symbol)
      (argumentArity : arguments.length = symbol.arity)
      (argumentsDefined : ∀ x ∈ arguments, ∃ location, store x = some location)
      (validStore : bodyStore.Valid bottom)
      (agrees : List.Forall₂ (fun parameter argument => bodyStore parameter = store argument)
        rule.parameters arguments)
      (body : SatisfiesAtoms sid κ bottom bodyStore heap rule.body) :
      SatisfiesAtom sid κ bottom store heap (.pred symbol arguments)

/-- Satisfaction of a separating conjunction of atoms. -/
inductive SatisfiesAtoms (sid : SID) (κ : Nat) {Location : Type u}
    (bottom : Location) : Store Location → Heap Location → List Atom → Prop where
  /-- The empty conjunction holds in the empty heap. -/
  | nil {store heap} (empty : heap.IsEmpty) :
      SatisfiesAtoms sid κ bottom store heap []
  /-- A nonempty conjunction splits the heap into disjoint head and tail heaps. -/
  | cons {store heap headHeap tailHeap atom atoms}
      (disjoint : headHeap.Disjoint tailHeap)
      (combined : heap = headHeap.union tailHeap)
      (head : SatisfiesAtom sid κ bottom store headHeap atom)
      (tail : SatisfiesAtoms sid κ bottom store tailHeap atoms) :
      SatisfiesAtoms sid κ bottom store heap (atom :: atoms)

end

/-- Satisfaction of a separation-logic formula by a store and a heap. -/
inductive Satisfies (sid : SID) (κ : Nat) {Location : Type*}
    (bottom : Location) : Store Location → Heap Location → Formula → Prop where
  /-- Lift atomic satisfaction to formulas. -/
  | atom {store heap value} (holds : SatisfiesAtom sid κ bottom store heap value) :
      Satisfies sid κ bottom store heap (.atom value)
  /-- Separating conjunction splits the heap into disjoint parts. -/
  | sep {store heap leftHeap rightHeap left right}
      (disjoint : leftHeap.Disjoint rightHeap)
      (combined : heap = leftHeap.union rightHeap)
      (leftHolds : Satisfies sid κ bottom store leftHeap left)
      (rightHolds : Satisfies sid κ bottom store rightHeap right) :
      Satisfies sid κ bottom store heap (.sep left right)
  /-- The left disjunct suffices for a disjunction. -/
  | disjLeft {store heap left right}
      (holds : Satisfies sid κ bottom store heap left) :
      Satisfies sid κ bottom store heap (.disj left right)
  /-- The right disjunct suffices for a disjunction. -/
  | disjRight {store heap left right}
      (holds : Satisfies sid κ bottom store heap right) :
      Satisfies sid κ bottom store heap (.disj left right)
  /-- An existential formula holds after assigning its variable a non-bottom location. -/
  | exists_ {store heap bound body location}
      (validStore : Store.Valid bottom (Function.update store bound (some location)))
      (holds : Satisfies sid κ bottom (Function.update store bound (some location)) heap body) :
      Satisfies sid κ bottom store heap (.exists_ bound body)

/-- An entailment problem has a quantifier-free left formula, an arbitrary right formula, a record
size, and a finite system of inductive definitions. -/
structure EntailmentProblem where
  /-- Number of locations stored in each heap cell. -/
  recordSize : Nat
  /-- Quantifier-free left side of the entailment. -/
  left : Formula
  /-- Right side of the entailment. -/
  right : Formula
  /-- System interpreting predicate atoms. -/
  sid : SID
  /-- The left formula has no existential quantifier. -/
  leftQuantifierFree : left.QuantifierFree
  /-- Formulas, rule heads, and rule bodies use the declared record sizes and predicate arities. -/
  syntaxWellFormed :
    left.WellFormed recordSize ∧ right.WellFormed recordSize ∧ sid.WellFormed recordSize

namespace EntailmentProblem

/-- An entailment problem is well formed when its formulas and system of inductive definitions use
its declared record size. -/
def WellFormed (problem : EntailmentProblem) : Prop :=
  problem.left.WellFormed problem.recordSize ∧
    problem.right.WellFormed problem.recordSize ∧
    problem.sid.WellFormed problem.recordSize

/-- Validity over a fixed countably infinite location type and distinguished bottom location. -/
def ValidAt (problem : EntailmentProblem) (Location : Type*)
    (bottom : Location) : Prop :=
  ∀ (store : Store Location) (heap : Heap Location),
    Store.Valid bottom store →
      Heap.Valid problem.recordSize bottom heap →
      Satisfies problem.sid problem.recordSize bottom store heap problem.left →
      Satisfies problem.sid problem.recordSize bottom store heap problem.right

/-- An entailment problem is valid when every structure satisfying its left formula also satisfies
its right formula. -/
def Valid (problem : EntailmentProblem) : Prop :=
  ∀ (Location : Type*) [Countable Location] [Infinite Location]
    (bottom : Location), problem.ValidAt Location bottom

/-- The system is progressing for the left side of the problem. -/
def LeftProgressing (problem : EntailmentProblem) : Prop :=
  problem.sid.ProgressingFor problem.recordSize problem.left

/-- The system is progressing for the right side of the problem. -/
def RightProgressing (problem : EntailmentProblem) : Prop :=
  problem.sid.ProgressingFor problem.recordSize problem.right

/-- The system is connected for the left side of the problem. -/
def LeftConnected (problem : EntailmentProblem) : Prop :=
  problem.sid.ConnectedFor problem.recordSize problem.left

/-- The system is connected for the right side of the problem. -/
def RightConnected (problem : EntailmentProblem) : Prop :=
  problem.sid.ConnectedFor problem.recordSize problem.right

/-- The system is established for the left side of the problem. -/
def LeftEstablished (problem : EntailmentProblem) : Prop :=
  problem.sid.EstablishedFor problem.left

/-- The system is established for the right side of the problem. -/
def RightEstablished (problem : EntailmentProblem) : Prop :=
  problem.sid.EstablishedFor problem.right

/-- The problem is progressing on both sides. -/
def Progressing (problem : EntailmentProblem) : Prop :=
  problem.LeftProgressing ∧ problem.RightProgressing

/-- The problem is connected on both sides. -/
def Connected (problem : EntailmentProblem) : Prop :=
  problem.LeftConnected ∧ problem.RightConnected

/-- The problem is established on both sides. -/
def Established (problem : EntailmentProblem) : Prop :=
  problem.LeftEstablished ∧ problem.RightEstablished

/-- **Progressing, connected, and left-established entailment problems.** The problem structure
already guarantees well-formed syntax and a quantifier-free left side. It belongs to this class
exactly when every rule relevant to either side is progressing and connected, and every rule
relevant to the left side is established. Progress and connectivity are therefore required on both
sides, while establishment is a left-side condition.

Source: Echenim, Iosif, and Peltier (2021), Definition 4. -/
def IsProgressingConnectedLeftEstablished (problem : EntailmentProblem) : Prop :=
  problem.Progressing ∧ problem.Connected ∧ problem.LeftEstablished

end EntailmentProblem

end Cslib.SeparationLogic.InductiveEntailment
