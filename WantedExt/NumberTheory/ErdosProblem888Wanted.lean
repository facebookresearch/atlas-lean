/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/888.lean` (google-deepmind/formal-conjectures, commit
d7062203f944677a5ab1d7bc02f6fc201799a27a):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 888
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.NumberTheory.ErdosProblem888Wanted

/-! Source record `FC-ErdosProblem888`, ported from FormalConjectures
`ErdosProblems/888.lean` and checked against erdosproblems.com/888.
Pinned Mathlib has no `≫` notation, so the primes variant is stated as
reversed `=O[atTop]`. Status: claimed resolved (unrefereed)
(GPT-5.5 Pro; Sárközy/primes/semiprimes bounds). -/

/-- Square-product condition for subsets of `{1, …, n}`. -/
def RequiredCondition (A : Finset ℕ) (n : ℕ) : Prop :=
  A ⊆ Finset.Ioc 0 n ∧ ∀ᵉ (a ∈ A) (b ∈ A) (c ∈ A) (d ∈ A),
  a ≤ b → b ≤ c → c ≤ d → IsSquare (a * b * c * d) → a * d = b * c

/-- Some qualifying `A` has cardinality `k`. -/
def p (n : ℕ) (k : ℕ) : Prop := ∃ A : Finset ℕ, RequiredCondition A n ∧ A.card = k

open scoped Classical in
/-- Largest qualifying-set size: Theta, little-o, and lower bounds. -/
def conjecture : Prop :=
  ((fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ)) =Θ[atTop]
    (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log n) / Real.log n)) ∧
  ((fun n ↦ (Nat.findGreatest (p n) n : ℝ)) =o[atTop] (Nat.cast : ℕ → ℝ)) ∧
  ((fun n : ℕ ↦ (n : ℝ) / Real.log n) =O[atTop]
    (fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ))) ∧
  (∃ c : ℕ → ℝ, c =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n : ℕ in atTop,
    (1 + c n) * ((n : ℝ) * Real.log (Real.log n) / Real.log n) ≤ Nat.findGreatest (p n) n)

/--
Claimed to hold (unrefereed): All four conjuncts are supported. (1) Theta: draft Theorem 1.1 plus the pinned
Lean proof of the identical FC statement. (2) o(n) and (3) n/log n = O(F) follow from (1). (4)
the (1+o(1)) lower bound with constant 1 comes from primes ∪ semiprimes (Cambie–Weisenberg,
recorded on the maintained page; counts ~ n log log n/log n by Landau). As a sanity check, an
exhaustive test of primes ∪ squarefree semiprimes up to 400 found no violating quadruple. Single
target, is claimed to hold. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Erdős Problems #888, https://www.erdosproblems.com/888; A
square-product rigidity problem of Erdős, Sárközy and Sós (draft, 24 April 2026),
https://www.ulam.ai/research/erdos888.pdf; plby/lean-proofs, Erdos888.lean, theorem erdos_888
(commit dfe2d78),
https://github.com/plby/lean-proofs/blob/dfe2d78128b493c572cf525b1b8edf4897fb7664/src/latest/ErdosProblems/Erdos888.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem888`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem888Wanted
