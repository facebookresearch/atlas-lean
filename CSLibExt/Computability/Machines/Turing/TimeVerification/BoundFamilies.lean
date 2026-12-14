/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.NNReal.Defs

/-! # Polynomial and exponential families of time budgets -/

@[expose] public section

open scoped NNReal

namespace Cslib.Turing.TimeVerification

/-- The polynomial family of nonnegative real budgets consists of functions that agree
with a real polynomial on all natural input lengths. There is no separate restriction
on the coefficients, and constant functions are included.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Definitions of problems”, p. 5. -/
def polynomialBounds : Set (ℕ → ℝ≥0) :=
  {T | ∃ p : Polynomial ℝ, ∀ n, (T n : ℝ) = p.eval (n : ℝ)}

/-- The exponential family of nonnegative real budgets consists of functions of the form
`c * exp (p(n))`, with a nonnegative real constant `c` and a real polynomial exponent.
It includes all constant budgets and is a family of functions, not of languages.

Source: D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/abs/1307.3648v2), §2, “Definitions of problems”, p. 5, and Corollary 3.5.

The paper names the family but does not give a formula. We use the exponential-of-polynomial
convention, with a scale factor to include the zero budget as well as positive constants. -/
def exponentialBounds : Set (ℕ → ℝ≥0) :=
  {T | ∃ (c : ℝ≥0) (p : Polynomial ℝ), ∀ n, (T n : ℝ) = (c : ℝ) * Real.exp (p.eval n)}

end Cslib.Turing.TimeVerification
