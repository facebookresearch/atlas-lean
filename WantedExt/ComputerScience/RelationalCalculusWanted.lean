/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.RelationalAlgebra
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Relational calculus and domain independence

S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley,
1995, §§5.3–5.4, Algorithm 5.4.3 and Theorem 5.4.6.
-/

@[expose] public section

namespace Cslib.Databases.RelationalCalculusStatement

inductive Term (D : Type*) where
  | var (x : ℕ)
  | const (c : D)

def Term.eval {D : Type*} (v : ℕ → D) : Term D → D
  | .var x => v x
  | .const c => c

def Term.vars {D : Type*} : Term D → Finset ℕ
  | .var x => {x}
  | .const _ => ∅

def Term.constants {D : Type*} : Term D → Set D
  | .var _ => ∅
  | .const c => {c}

def Term.rename {D : Type*} (ρ : ℕ → ℕ) : Term D → Term D
  | .var x => .var (ρ x)
  | .const c => .const c

/-- First-order formulas with named variables, constants, equality and schema-indexed atoms. -/
inductive Formula {N A : Type*} (S : N → Finset A) (D : Type*) where
  | rel (r : N) (args : S r → Term D)
  | eq (s t : Term D)
  | conj (p q : Formula S D)
  | disj (p q : Formula S D)
  | neg (p : Formula S D)
  | ex (x : ℕ) (p : Formula S D)
  | all (x : ℕ) (p : Formula S D)

def Formula.vars {N A D : Type*} [DecidableEq A] {S : N → Finset A} :
    Formula S D → Finset ℕ
  | .rel _ args => Finset.univ.biUnion fun a => (args a).vars
  | .eq s t => s.vars ∪ t.vars
  | .conj p q | .disj p q => p.vars ∪ q.vars
  | .neg p => p.vars
  | .ex x p | .all x p => p.vars.erase x

def Formula.constants {N A D : Type*} {S : N → Finset A} : Formula S D → Set D
  | .rel _ args => {c | ∃ a, c ∈ (args a).constants}
  | .eq s t => s.constants ∪ t.constants
  | .conj p q | .disj p q => p.constants ∪ q.constants
  | .neg p | .ex _ p | .all _ p => p.constants

/-- Allocate distinct bound names outside the free names. -/
def Formula.rectify {N A D : Type*} {S : N → Finset A} (p : Formula S D)
    (ρ : ℕ → ℕ) (fresh : ℕ) : Formula S D × ℕ := match p with
  | .rel r args => (.rel r (fun a => (args a).rename ρ), fresh)
  | .eq s t => (.eq (s.rename ρ) (t.rename ρ), fresh)
  | .conj p q =>
    let (p', fresh') := p.rectify ρ fresh
    let (q', fresh'') := q.rectify ρ fresh'
    (.conj p' q', fresh'')
  | .disj p q =>
    let (p', fresh') := p.rectify ρ fresh
    let (q', fresh'') := q.rectify ρ fresh'
    (.disj p' q', fresh'')
  | .neg p =>
    let (p', fresh') := p.rectify ρ fresh
    (.neg p', fresh')
  | .ex x p =>
    let (p', fresh') := p.rectify (Function.update ρ x fresh) (fresh + 1)
    (.ex fresh p', fresh')
  | .all x p =>
    let (p', fresh') := p.rectify (Function.update ρ x fresh) (fresh + 1)
    (.all fresh p', fresh')

/-- Quantifiers range over `U`; relation atoms use the existing named tuple carrier. -/
def Formula.Sat {N A D : Type*} [DecidableEq A] {S : N → Finset A}
    (I : N → Finset (Tuple A D)) (U : Set D) (v : ℕ → D) : Formula S D → Prop
  | .rel r args => (fun a => if h : a ∈ S r then some ((args ⟨a, h⟩).eval v)
      else none) ∈ I r
  | .eq s t => s.eval v = t.eval v
  | .conj p q => p.Sat I U v ∧ q.Sat I U v
  | .disj p q => p.Sat I U v ∨ q.Sat I U v
  | .neg p => ¬p.Sat I U v
  | .ex x p => ∃ c ∈ U, p.Sat I U (Function.update v x c)
  | .all x p => ∀ c ∈ U, p.Sat I U (Function.update v x c)

/-- Eliminate universals and push negations to atoms or existential blocks. -/
def Formula.pushNeg {N A D : Type*} {S : N → Finset A} (p : Formula S D)
    (negative : Bool) : Formula S D := match p with
  | .rel .. | .eq .. => if negative then p.neg else p
  | .conj p q => if negative then (p.pushNeg true).disj (q.pushNeg true)
      else (p.pushNeg false).conj (q.pushNeg false)
  | .disj p q => if negative then (p.pushNeg true).conj (q.pushNeg true)
      else (p.pushNeg false).disj (q.pushNeg false)
  | .neg p => p.pushNeg (!negative)
  | .ex x p => if negative then (p.pushNeg false).ex x |>.neg
      else (p.pushNeg false).ex x
  | .all x p => if negative then (p.pushNeg true).ex x
      else (p.pushNeg true).ex x |>.neg

/-- Append conjunctions into one right-associated block, preserving quantifier scopes. -/
def Formula.appendConj {N A D : Type*} {S : N → Finset A} :
    Formula S D → Formula S D → Formula S D
  | .conj p q, r => p.appendConj (q.appendConj r)
  | p, q => .conj p q

/-- Flatten adjacent conjunctions after normalizing their children. -/
def Formula.flatten {N A D : Type*} {S : N → Finset A} : Formula S D → Formula S D
  | .rel r args => .rel r args
  | .eq s t => .eq s t
  | .conj p q => p.flatten.appendConj q.flatten
  | .disj p q => .disj p.flatten q.flatten
  | .neg p => .neg p.flatten
  | .ex x p => .ex x p.flatten
  | .all x p => .all x p.flatten

/-- Safe-range normal form: rename apart, eliminate universals, push negations and flatten. -/
def Formula.rangeNormalForm {N A D : Type*} [DecidableEq A] {S : N → Finset A}
    (p : Formula S D) : Formula S D :=
  ((p.rectify id (p.vars.sup id + 1)).1.pushNeg false).flatten

/-- Positive restrictions and equality edges in a conjunction; `ok` checks bound variables. -/
structure RangeInfo where
  seeds : Finset ℕ
  edges : Finset (ℕ × ℕ) := ∅
  ok : Bool := true

/-- Equality propagation needs at most as many rounds as there are edge endpoints. -/
def RangeInfo.bounds (s : RangeInfo) : Finset ℕ :=
  (List.range (s.edges.biUnion fun e => {e.1, e.2}).card).foldl
    (fun xs _ => xs ∪ s.edges.biUnion fun e => if e.1 ∈ xs then {e.2} else ∅) s.seeds

def RangeInfo.ofEq {D : Type*} : Term D → Term D → RangeInfo
  | .var x, .var y => ⟨∅, {(x, y), (y, x)}, true⟩
  | .var x, .const _ | .const _, .var x => { seeds := {x} }
  | .const _, .const _ => { seeds := ∅ }

def Formula.scan {N A D : Type*} [DecidableEq A] {S : N → Finset A} :
    Formula S D → RangeInfo
  | .rel _ args => { seeds := Finset.univ.biUnion fun a => (args a).vars }
  | .eq s t => RangeInfo.ofEq s t
  | .conj p q => ⟨p.scan.seeds ∪ q.scan.seeds, p.scan.edges ∪ q.scan.edges,
      p.scan.ok && q.scan.ok⟩
  | .disj p q => { seeds := p.scan.bounds ∩ q.scan.bounds, ok := p.scan.ok && q.scan.ok }
  | .neg p => { seeds := ∅, ok := p.scan.ok }
  | .ex x p =>
    { seeds := p.scan.bounds.erase x
      ok := p.scan.ok && decide (x ∈ p.scan.bounds) }
  | .all _ _ => { seeds := ∅, ok := false }

/-- The source's local range analysis; `none` is failure, distinct from `some ∅`.
Conjunctions pool their seeds and equality edges before closure. Existential bodies are
checked independently, and a failed check propagates through every enclosing connective. -/
def Formula.rangeRestriction {N A D : Type*} [DecidableEq A] {S : N → Finset A}
    (p : Formula S D) : Option (Finset ℕ) :=
  let s := p.rangeNormalForm.scan
  if s.ok then some s.bounds else none

/-- A successful range analysis must restrict exactly the formula's free variables. -/
def Formula.SafeRange {N A D : Type*} [DecidableEq A] {S : N → Finset A}
    (p : Formula S D) : Prop :=
  p.rangeRestriction = some p.vars

instance {N A D : Type*} [DecidableEq A] {S : N → Finset A} (p : Formula S D) :
    Decidable p.SafeRange :=
  inferInstanceAs (Decidable (p.rangeRestriction = some p.vars))

/-- Executable safe-range membership, requiring no value equality or semantic oracle. -/
def Formula.safeRangeCheck {N A D : Type*} [DecidableEq A] {S : N → Finset A}
    (p : Formula S D) : Bool := decide p.SafeRange

/-- The query `{x₁, …, xₖ | φ}` lists exactly the free variables of its body. -/
structure Query {N A : Type*} [DecidableEq A] (S : N → Finset A) (D : Type*) (k : ℕ) where
  head : Fin k → ℕ
  body : Formula S D
  freeVars : body.vars = Finset.univ.image head

/-- Values from every relation of the instance, together with the formula's constants. -/
def Query.activeDomain {N A D : Type*} [DecidableEq A] {S : N → Finset A} {k : ℕ}
    (q : Query S D k) (I : N → Finset (Tuple A D)) : Set D :=
  {c | ∃ r, ∃ t ∈ I r, ∃ a, t a = some c} ∪ q.body.constants

/-- Natural answers in a fixed domain, with head values also ranging over that domain. -/
def Query.answer {N A D : Type*} [DecidableEq A] {S : N → Finset A} {k : ℕ}
    (q : Query S D k) (I : N → Finset (Tuple A D)) (U : Set D) : Set (Tuple (Fin k) D) :=
  {t | ∃ v : ℕ → D, (∀ i, v (q.head i) ∈ U) ∧ q.body.Sat I U v ∧
      t = fun i => some (v (q.head i))}

/-- Active-domain semantics uses the instance values and formula constants as its domain. -/
def Query.activeAnswer {N A D : Type*} [DecidableEq A] {S : N → Finset A} {k : ℕ}
    (q : Query S D k) (I : N → Finset (Tuple A D)) : Set (Tuple (Fin k) D) :=
  q.answer I (q.activeDomain I)

/-- Answers agree for every pair of domains containing the instance values and constants. -/
def Query.DomainIndependent {N A D : Type*} [DecidableEq A] {S : N → Finset A} {k : ℕ}
    (q : Query S D k) : Prop :=
  ∀ I, Expr.Conforms S I → ∀ U V : Set D,
    q.activeDomain I ⊆ U → q.activeDomain I ⊆ V → q.answer I U = q.answer I V

/-- **Safe-range relational calculus.** For a finite database schema and a nonempty value
carrier, safe-range membership is decidable by syntax, and every safe-range query is domain
independent. Thus its natural answer in any domain containing the active domain and formula
constants equals its active-domain answer. Instances consist of finite relations conforming
to the named schema; domains may be finite or infinite.

Source: S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley,
1995, §§5.3–5.4, Algorithm 5.4.3 and the domain-independence claim of Theorem 5.4.6. -/
theorem_wanted safeRange_domainIndependent {N A D : Type*} [Fintype N] [DecidableEq A]
    [Nonempty D] (S : N → Finset A) :
    ∀ (k : ℕ) (q : Query S D k), q.body.SafeRange → q.DomainIndependent ∧
      ∀ I, Expr.Conforms S I → ∀ U : Set D,
        q.activeDomain I ⊆ U → q.answer I U = q.activeAnswer I

end Cslib.Databases.RelationalCalculusStatement
