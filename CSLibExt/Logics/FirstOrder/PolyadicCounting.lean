/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Pairing

/-!
# Monadic first-order logic with polyadic counting on finite models

A comparison binds two independent blocks of variables, possibly with different arities.
It compares the numbers of satisfying ordered tuples, including tuples with repeated entries.
Indices beyond a block continue to designate the outer assignment. Predicate symbols and
variable indices are natural numbers. The syntax has a fixed constructor-based encoding.

Source: J. van Benthem and T. Icard, *Interleaving logic and counting*, §5, arXiv:2507.05219v1,
pp. 25–27. This module defines the logic; the undecidability statement is separate.
-/

@[expose] public section

namespace Cslib.Logic.PolyadicCounting

/-- **Formulas of monadic first-order logic with polyadic counting.** De Bruijn syntax over
countably many unary predicate symbols, with equality. `bot` is falsity, `neg` negation and `conj`
conjunction. `pred p i` says that variable `i` has unary property `p`, and `equal i j` that
variables `i` and `j` are equal. `ex φ` binds index 0 of `φ`, and outer index `j` becomes `j + 1`.
`ge k φ m ψ` says that at least as many `k`-tuples satisfy `φ` as `m`-tuples satisfy `ψ`: in `φ`
the indices below `k` are the tuple's coordinates and index `k + j` is outer index `j`; likewise
with `m` in `ψ`. -/
inductive Formula where
  | bot
  | pred (p i : ℕ)
  | equal (i j : ℕ)
  | neg (φ : Formula)
  | conj (φ ψ : Formula)
  | ex (φ : Formula)
  | ge (k : ℕ) (φ : Formula) (m : ℕ) (ψ : Formula)
  deriving DecidableEq

/-- **Codes of polyadic counting formulas.** The code of a formula is `Nat.pair t c`, where
`t = 0, …, 6` is the position of its constructor in `bot`, `pred`, `equal`, `neg`, `conj`, `ex`,
`ge`, and `c` pairs its fields: `0` for `bot`, `Nat.pair p i` for `pred p i`, `Nat.pair i j` for
`equal i j`, `φ.code` for `neg φ` and `ex φ`, `Nat.pair φ.code ψ.code` for `conj φ ψ`, and
`Nat.pair (Nat.pair k φ.code) (Nat.pair m ψ.code)` for `ge k φ m ψ`. -/
def Formula.code : Formula → ℕ
  | .bot => Nat.pair 0 0
  | .pred p i => Nat.pair 1 (Nat.pair p i)
  | .equal i j => Nat.pair 2 (Nat.pair i j)
  | .neg φ => Nat.pair 3 φ.code
  | .conj φ ψ => Nat.pair 4 (Nat.pair φ.code ψ.code)
  | .ex φ => Nat.pair 5 φ.code
  | .ge k φ m ψ => Nat.pair 6 (Nat.pair (Nat.pair k φ.code) (Nat.pair m ψ.code))

/-- Formula codes identify the parse tree, including each bound tuple's arity. -/
theorem Formula.code_injective : Function.Injective Formula.code := by
  intro φ
  induction φ <;> intro ψ <;> cases ψ <;> simp [Formula.code, Nat.pair_eq_pair] <;> grind

/-- Whether every free index is among the first `n`. Scope zero singles out sentences. -/
def Formula.Scoped (n : ℕ) : Formula → Prop
  | .bot => True
  | .pred _ i => i < n
  | .equal i j => i < n ∧ j < n
  | .neg φ => φ.Scoped n
  | .conj φ ψ => φ.Scoped n ∧ ψ.Scoped n
  | .ex φ => φ.Scoped (n + 1)
  | .ge k φ m ψ => φ.Scoped (n + k) ∧ ψ.Scoped (n + m)

/-- Extend an assignment by a whole tuple: coordinate `i < k` denotes the `i`th component;
`k + j` denotes the old coordinate `j`. -/
def prepend {D : Type*} {k : ℕ} (u : Fin k → D) (ρ : ℕ → D) (i : ℕ) : D :=
  if h : i < k then u ⟨i, h⟩ else ρ (i - k)

/-- Number of satisfying ordered tuples in the full Cartesian power, not the number of
subsets or of tuples with distinct entries. A true nullary predicate has count one. -/
def tupleCount (n k : ℕ) (p : (Fin k → Fin n) → Bool) : ℕ :=
  (Finset.univ.filter (fun u ↦ p u = true)).card

/-- **Truth of a polyadic counting formula.** Evaluate a formula on the carrier `Fin n`, with
`P p` interpreting the unary symbol `p` and `ρ` assigning the variable indices. `bot` is false;
`pred p i` holds when `P p (ρ i)`; `equal i j` holds when `ρ i = ρ j`; `neg` and `conj` are
negation and conjunction. `ex φ` holds when `φ` holds for some element `x` of the carrier at
index 0, with outer index `j` at `j + 1`. `ge k φ m ψ` holds when the number of tuples
`u : Fin k → Fin n` for which `φ` holds under `prepend u ρ` is at least the number of tuples
`v : Fin m → Fin n` for which `ψ` holds under `prepend v ρ`; both counts range over all ordered
tuples, repeated entries included (`tupleCount`). -/
def Formula.eval {n : ℕ} (P : ℕ → Fin n → Bool) (ρ : ℕ → Fin n) : Formula → Bool
  | .bot => false
  | .pred p i => P p (ρ i)
  | .equal i j => ρ i == ρ j
  | .neg φ => !(φ.eval P ρ)
  | .conj φ ψ => φ.eval P ρ && ψ.eval P ρ
  | .ex φ => (List.finRange n).any fun x ↦ φ.eval P (prepend (k := 1) (fun _ ↦ x) ρ)
  | .ge k φ m ψ => decide (tupleCount n m (fun u ↦ ψ.eval P (prepend u ρ)) ≤
      tupleCount n k (fun u ↦ φ.eval P (prepend u ρ)))

/-- Finite satisfiability allows an assignment to the free variables. Any nonempty finite
carrier can be relabeled by `Fin (n + 1)`; the interpretation of its unary symbols is arbitrary. -/
def FiniteSat (φ : Formula) : Prop :=
  ∃ (n : ℕ) (P : ℕ → Fin (n + 1) → Bool) (ρ : ℕ → Fin (n + 1)), φ.eval P ρ = true

/-- Formula codes of the finite satisfiability problem, using the fixed encoding of syntax. -/
def finiteSatCodes : Set ℕ := Formula.code '' {φ : Formula | FiniteSat φ}

/-- Membership of a well-formed input code is exactly satisfiability of that formula. -/
theorem code_mem_finiteSatCodes (φ : Formula) : φ.code ∈ finiteSatCodes ↔ FiniteSat φ :=
  Formula.code_injective.mem_set_image

/-- A finitely valid sentence is closed and true on every nonempty finite carrier, for every
interpretation of the predicates and every assignment. An open tautology is not a sentence. -/
def FiniteValidSentence (φ : Formula) : Prop :=
  φ.Scoped 0 ∧ ∀ (n : ℕ) (P : ℕ → Fin (n + 1) → Bool) (ρ : ℕ → Fin (n + 1)), φ.eval P ρ = true

/-- Numeric codes of the finitely valid closed sentences, with the same syntactic numbering
as the finite satisfiability problem. Noncodes are not included. -/
def finiteValidCodes : Set ℕ := Formula.code '' {φ : Formula | FiniteValidSentence φ}

/-- For a code of a formula the finite validity language tests both closure and validity. -/
theorem code_mem_finiteValidCodes (φ : Formula) :
    φ.code ∈ finiteValidCodes ↔ FiniteValidSentence φ :=
  Formula.code_injective.mem_set_image

/-- When all tuples qualify, their count is the cardinality of the Cartesian power. -/
theorem tupleCount_true (n k : ℕ) : tupleCount n k (fun _ ↦ true) = n ^ k := by
  simp [tupleCount]

end Cslib.Logic.PolyadicCounting
