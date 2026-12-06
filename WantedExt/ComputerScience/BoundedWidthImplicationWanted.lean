/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bounded-width implication

Clause subsets are represented by sets of positions in the formula's clause list.
Repeated clauses may therefore have different positions; repeating a clause does not
change its semantics, and choosing one position for each distinct clause preserves
the bound on the number of clauses.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.BoundedWidthImplication

open scoped BigOperators

/-- A partial Boolean assignment, with `none` denoting an unset variable. -/
abbrev PartialAssignment := Nat → Option Bool

/-- A total assignment agrees with every value set by the partial assignment. -/
def Extends (τ : PartialAssignment) (v : Nat → Bool) : Prop :=
  ∀ (y : Nat) (c : Bool), τ y = some c → v y = c

/-- Some at-most-`s` clause subset forces the indicated value under the partial assignment. -/
def SImplied (φ : CNF) (τ : PartialAssignment) (s x : Nat) (b : Bool) : Prop :=
  ∃ ψ : Finset (Fin φ.length), ψ.card ≤ s ∧
    ∀ v : Nat → Bool, Extends τ v →
      (∀ i ∈ ψ, (φ.get i).Satisfies v) → v x = b

/-- The nonempty clause subsets of size at most `s` enumerated by the search. -/
def clauseSubsets (φ : CNF) (s : Nat) : Finset (Finset (Fin φ.length)) :=
  (Finset.range s).biUnion fun j =>
    (Finset.univ : Finset (Fin φ.length)).powersetCard (j + 1)

/-- One literal position in each selected clause. -/
abbrev LiteralSelection (φ : CNF) (ψ : Finset (Fin φ.length)) :=
  (i : ψ) → Fin (φ.get i.val).length

/-- All choices of one literal position per selected clause. -/
def literalSelections (φ : CNF) (ψ : Finset (Fin φ.length)) :
    Finset (LiteralSelection φ ψ) :=
  Finset.univ

/-- The literal at a chosen position. -/
def selectedLiteral (φ : CNF) (ψ : Finset (Fin φ.length))
    (choice : LiteralSelection φ ψ) (i : ψ) : Nat × Bool :=
  (φ.get i.val).get (choice i)

/-- Check agreement of the selected literals with each other, `τ`, and `x = c`. -/
def selectionConsistent (φ : CNF) (τ : PartialAssignment) (x : Nat) (c : Bool)
    (ψ : Finset (Fin φ.length)) (choice : LiteralSelection φ ψ) : Bool :=
  decide (∀ i : ψ,
    let l := selectedLiteral φ ψ choice i
    (τ l.1 = none ∨ τ l.1 = some l.2) ∧
    (l.1 = x → l.2 = c) ∧
    ∀ j : ψ,
      let m := selectedLiteral φ ψ choice j
      l.1 = m.1 → l.2 = m.2)

/-- Exhaustive search for a clause subset with no consistent opposite-value selection. -/
def implicationSearch (φ : CNF) (τ : PartialAssignment) (s x : Nat) (b : Bool) : Bool :=
  decide (∃ ψ ∈ clauseSubsets φ s,
    ∀ choice ∈ literalSelections φ ψ, selectionConsistent φ τ x (!b) ψ choice = false)

/-- **Bounded-width implication and its exhaustive decision procedure.** For `s ≥ 1` and a
variable `x` unset in `τ`, the search returns true exactly when some subset of at most `s`
clauses forces `x = b` under every total assignment extending `τ` and satisfying that subset.
The implied value is `b` exactly when the search succeeds for `b` and fails for its complement.
The search enumerates at most `∑ j ≤ s, choose φ.length j` clause subsets and at most `k^s`
literal selections for each subset when every clause has width at most `k`.

The empty subset cannot force an unset variable, so it is omitted from the search. This
also makes the uniform bound valid at width zero: every enumerated subset then has no
literal selections. No satisfiability assumption is imposed; an inconsistent subset can
force both polarities, in which case neither is an implied value.

Sources: R. Paturi, P. Pudlák, M. E. Saks and F. Zane, *An Improved Exponential-Time Algorithm
for k-SAT*, Journal of the ACM 52(3), 2005; T. Hertli, *3-SAT Faster and Simpler: Unique-SAT
Bounds for PPSZ Hold in General*, FOCS, 2011, Section 2 (s-implication). -/
theorem_wanted boundedWidthImplication (φ : CNF) (τ : PartialAssignment) (s x : Nat)
    (hs : 1 ≤ s) (hx : τ x = none) :
    (∀ b : Bool, implicationSearch φ τ s x b = true ↔ SImplied φ τ s x b) ∧
    (∀ b : Bool,
      (implicationSearch φ τ s x b = true ∧ implicationSearch φ τ s x (!b) = false) ↔
        (SImplied φ τ s x b ∧ ¬SImplied φ τ s x (!b))) ∧
    (clauseSubsets φ s).card ≤ ∑ j ∈ Finset.range (s + 1), Nat.choose φ.length j ∧
    (∀ (k : Nat), (∀ C ∈ φ, C.length ≤ k) →
      ∀ ψ ∈ clauseSubsets φ s, (literalSelections φ ψ).card ≤ k ^ s)

end Cslib.Logic.LegacyPL.BoundedWidthImplication

end
