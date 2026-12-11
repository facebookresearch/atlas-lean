/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Squarefree.Basic
public import MathlibExt.NumberTheory.QuadraticIrrationalCFClassification
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistence
public import MathlibExt.NumberTheory.SymmetricContinuantParity
public import MathlibExt.NumberTheory.SymmetricConvergentDenParity
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceHalfOneAddSqrtPeriodicCFObstructionCountOfOdd
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfOdd
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfEven

/-!
# Fundamental unit from the period of `√d` (statement)

Statement-only target from Jun Ho Lee, *Classification for Existence of the Continued Fraction
Expansions of √D and (1 + √D)/2*, INTEGERS 24 (2024), Article A50, Theorem 1, stated with
Mathlib's regular continued fraction `GenContFract.of √d` and its convergents. The existence
criteria for `√d` and `(1 + √d)/2` with a given symmetric period are proved in
`MathlibExt.NumberTheory.QuadraticIrrationalCFClassification`, which this module publicly
imports.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Fundamental unit from the period of $\sqrt{d}$.** Let $d \ge 2$ be a squarefree integer, let
$\varepsilon$ be the least real number $u > 1$ of the form $u = (x + y\sqrt{d})/2$ with
$x, y \in \mathbb{Z}$ and $x^2 - d y^2 = \pm 4$ (the fundamental unit of $\mathbb{Q}(\sqrt{d})$),
let $\sqrt{d} = [a_0; a_1, a_2, \dots]$ be the regular continued fraction of $\sqrt{d}$, with
convergents $p_k / q_k$ (so $p_0 = a_0$ and $q_0 = 1$), and let $l$ be the least positive integer
such that $a_{k+l} = a_k$ for all $k \ge 1$. Then $p_{l-1} + q_{l-1}\sqrt{d} = \varepsilon$, or
$p_{l-1} + q_{l-1}\sqrt{d} = \varepsilon^3$ and $d \equiv 5 \pmod 8$.

For squarefree $d$ the numbers $(x + y\sqrt{d})/2$ above are exactly the units of the ring of
integers of $\mathbb{Q}(\sqrt{d})$. The paper's positive squarefree $d$ is restricted to $d \ge 2$,
since $\mathbb{Q}(\sqrt{1})$ is not a quadratic field.

Source: Jun Ho Lee, *Classification for Existence of the Continued Fraction Expansions of √D and
(1 + √D)/2*, INTEGERS 24 (2024), Article A50, Theorem 1 (`integers-2024-A50-thm-1`). -/
public theorem_wanted fundamentalUnit_eq_convergent_or_cube (d : ℕ) (hd : Squarefree d)
    (hd2 : 2 ≤ d) (ε : ℝ)
    (hε : IsLeast {u : ℝ | 1 < u ∧ ∃ x y : ℤ,
      (x ^ 2 - d * y ^ 2 = 4 ∨ x ^ 2 - d * y ^ 2 = -4) ∧ u = (x + y * √(d : ℝ)) / 2} ε)
    (l : ℕ) (hl : IsLeast {l : ℕ | 0 < l ∧ ∀ k : ℕ,
      (GenContFract.of √(d : ℝ)).partDens.get? (k + l) =
        (GenContFract.of √(d : ℝ)).partDens.get? k} l) :
    (GenContFract.of √(d : ℝ)).nums (l - 1) + (GenContFract.of √(d : ℝ)).dens (l - 1) * √(d : ℝ) =
        ε ∨
      ((GenContFract.of √(d : ℝ)).nums (l - 1) +
          (GenContFract.of √(d : ℝ)).dens (l - 1) * √(d : ℝ) = ε ^ 3 ∧ d % 8 = 5)

end

end MetaMathlibExt
