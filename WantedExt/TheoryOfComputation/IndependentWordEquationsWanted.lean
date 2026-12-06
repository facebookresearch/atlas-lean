/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice

@[expose] public section

set_option autoImplicit false

namespace Cslib.IndependentWordEquationsWanted

open Cslib.AutomatedReasoning.StringConstraints

/-- A constant-free equation over exactly `n` available unknowns. -/
structure Equation (n : ℕ) where
  lhs : List (Fin n)
  rhs : List (Fin n)

/-- Embed the unknowns as variables, retaining the output alphabet `α`. -/
def Equation.toWordEq {n : ℕ} (α : Type*) (e : Equation n) : WordEq α (Fin n) where
  lhs := e.lhs.map Sum.inr
  rhs := e.rhs.map Sum.inr

def Equation.length {n : ℕ} (e : Equation n) : ℕ :=
  e.lhs.length + e.rhs.length

def Equation.occurrences {n : ℕ} (e : Equation n) (x : Fin n) : ℕ :=
  e.lhs.count x + e.rhs.count x

def Equation.IsTrivial {n : ℕ} (e : Equation n) : Prop :=
  e.lhs = e.rhs

def Equation.IsBalanced {n : ℕ} (e : Equation n) : Prop :=
  ∀ x : Fin n, e.lhs.count x = e.rhs.count x

/-- A set represents a finite or infinite system without repeated equations. -/
abbrev System (n : ℕ) := Set (Equation n)

/-- Assignments extend by concatenation and may send unknowns to the empty word. -/
def Solutions {n : ℕ} (α : Type*) (S : System n) : Set (Fin n → List α) :=
  {h | ∀ e ∈ S, WordEq.Satisfies h (e.toWordEq α)}

def Equivalent {n : ℕ} (α : Type*) (S T : System n) : Prop :=
  Solutions α S = Solutions α T

/-- No proper subsystem has the same solutions. -/
def Independent {n : ℕ} (α : Type*) (S : System n) : Prop :=
  ∀ T : System n, T ⊂ S → ¬ Equivalent α S T

/-- All unknown images are powers of one common word. -/
def Periodic {n : ℕ} {α : Type*} (h : Fin n → List α) : Prop :=
  ∃ t : FreeMonoid α, ∀ x : Fin n, ∃ k : ℕ, FreeMonoid.ofList (h x) = t ^ k

def HasNonperiodicSolution {n : ℕ} (α : Type*) (S : System n) : Prop :=
  ∃ h ∈ Solutions α S, ¬ Periodic h

def FinitePrefix {n : ℕ} (es : List (Equation n)) (i : ℕ) : System n :=
  {e | e ∈ es.take i}

/-- Every prefix extension, including the first, changes the solutions. -/
def FiniteDecreasingChain {n : ℕ} (α : Type*) (es : List (Equation n)) : Prop :=
  ∀ i : ℕ, i < es.length →
    ¬ Equivalent α (FinitePrefix es i) (FinitePrefix es (i + 1))

def InfinitePrefix {n : ℕ} (es : ℕ → Equation n) (i : ℕ) : System n :=
  {e | ∃ j : ℕ, j < i ∧ es j = e}

def InfiniteDecreasingChain {n : ℕ} (α : Type*) (es : ℕ → Equation n) : Prop :=
  ∀ i : ℕ, ¬ Equivalent α (InfinitePrefix es i) (InfinitePrefix es (i + 1))

/-- Naturals are embedded twice; `↑(⊤ : ℕ∞)` is `ub`, and `⊤` is infinity.
The inherited order satisfies `k < ub < ∞`. -/
abbrev ExtremalSize := WithTop ℕ∞

/-- Exact classification by attainable finite sizes and existence of an infinite object. -/
def IsExtremalSize (attainable : ℕ → Prop) (hasInfinite : Prop)
    (r : ExtremalSize) : Prop :=
  (hasInfinite ∧ r = ⊤) ∨
    (¬ hasInfinite ∧ r = (↑(⊤ : ℕ∞) : ExtremalSize) ∧
      ∀ k : ℕ, ∃ m : ℕ, k < m ∧ attainable m) ∨
    (∃ k : ℕ, r = (↑(k : ℕ∞) : ExtremalSize) ∧ ¬ hasInfinite ∧
      attainable k ∧ ∀ m : ℕ, attainable m → m ≤ k)

/-- The value `IS(n)` for an alphabet with at least two letters. -/
def IsIndependentSystemSize {n : ℕ} (α : Type*) [Nontrivial α]
    (r : ExtremalSize) : Prop :=
  IsExtremalSize
    (fun k => ∃ S : System n, Independent α S ∧ S.Finite ∧ S.ncard = k)
    (∃ S : System n, Independent α S ∧ S.Infinite) r

/-- The value `IS′(n)`; the system has one common nonperiodic solution. -/
def IsNonperiodicIndependentSystemSize {n : ℕ} (α : Type*) [Nontrivial α]
    (r : ExtremalSize) : Prop :=
  IsExtremalSize
    (fun k => ∃ S : System n,
      Independent α S ∧ HasNonperiodicSolution α S ∧ S.Finite ∧ S.ncard = k)
    (∃ S : System n, Independent α S ∧ HasNonperiodicSolution α S ∧ S.Infinite) r

/-- The value `DC(n)`, counting ordered equations in a decreasing chain. -/
def IsDecreasingChainSize {n : ℕ} (α : Type*) [Nontrivial α]
    (r : ExtremalSize) : Prop :=
  IsExtremalSize
    (fun k => ∃ es : List (Equation n), FiniteDecreasingChain α es ∧ es.length = k)
    (∃ es : ℕ → Equation n, InfiniteDecreasingChain α es) r

/-- Compactness means equivalence to a finite subsystem, for every finite unknown set. -/
def HasCompactness (α : Type*) : Prop :=
  ∀ (n : ℕ) (S : System n), ∃ T : System n, T ⊆ S ∧ T.Finite ∧ Equivalent α S T

/-- A system of constant-free word equations is independent exactly when, for
each equation, some possibly erasing assignment solves every other equation
and fails that equation. Witnesses may differ between equations and need not
be nonperiodic. The unknown set is finite; the system may be infinite.

Sources: J. Karhumäki and A. Saarela, "On maximal chains of systems of word
equations", Proceedings of the Steklov Institute of Mathematics 274 (2011),
116–123, arXiv:1506.02913v1, Sections 2 and 4; Š. Holub and J. Žemlička,
"Algebraic properties of word equations", Journal of Algebra 434 (2015),
283–301, arXiv:1403.1951v2, Sections 2 and 4. -/
public theorem_wanted independent_iff_equation_witness {n : ℕ} (α : Type*) (S : System n) :
  Independent α S ↔
    ∀ e ∈ S, ∃ h : Fin n → List α,
      (∀ f ∈ S, f ≠ e → WordEq.Satisfies h (f.toWordEq α)) ∧
        ¬ WordEq.Satisfies h (e.toWordEq α)

end Cslib.IndependentWordEquationsWanted
