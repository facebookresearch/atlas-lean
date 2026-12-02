/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.FactorialResidueAsymptotic.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.FactorialResidueAsymptotic

example : factorialResidues 0 = ∅ := by decide
example : factorialResidues 1 = ∅ := by decide
example : factorialResidues 2 = {1} := by decide
example : factorialResidues 5 = {1, 2, 4} := by decide
example : (factorialResidues 5).card = 3 := by decide
-- A source limit yields every strict lower bound below 1-1/e eventually along primes.
example (h : factorial_residue_density_limit) (b : ℝ) (hb : b < 1 - 1 / Real.exp 1) :
    ∀ᶠ p in (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}),
      b < ((factorialResidues p).card : ℝ) / (p : ℝ) :=
  (tendsto_order.mp h).1 b hb
