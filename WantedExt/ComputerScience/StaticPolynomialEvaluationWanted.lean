/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Eval.Defs

public section

namespace Cslib.Algorithms.Lean.CellProbe

/-- **Static polynomial evaluation problem.** For a finite field `F` with decidable equality
and `n ≥ 1`, the problem is a function `f : (Fin (n + 1) → F) × F → F` satisfying
`f (a, x) = (Polynomial.ofFn (n + 1) a).eval x` for every coefficient vector `a` and query `x`.
The vector lists coefficients from the constant term upward, representing
`P(X) = ∑ i : Fin (n + 1), a i * X ^ i.val`, of degree at most `n`.
Leading zero coefficients and the zero polynomial are permitted.
The input and query are paired as in `staticCellProbeStructure`.

Source: Kasper Green Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials",
FOCS (2012). -/
def_wanted staticPolynomialEvaluation (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (hn : 1 ≤ n) :
    {f : (Fin (n + 1) → F) × F → F //
      ∀ (a : Fin (n + 1) → F) (x : F), f (a, x) = (Polynomial.ofFn (n + 1) a).eval x}

end Cslib.Algorithms.Lean.CellProbe
