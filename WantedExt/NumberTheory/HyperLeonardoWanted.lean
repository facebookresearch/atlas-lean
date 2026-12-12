/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Sequences.LogConcaveConvolution
public import MathlibExt.NumberTheory.HyperLeonardo
public import MathlibExt.NumberTheory.HyperLeonardoHyperLeonardoConvex
public import MathlibExt.NumberTheory.HyperLeonardoHyperFibonacci
public import MathlibExt.NumberTheory.HyperLeonardoLogConcave
public import MathlibExt.NumberTheory.HyperLeonardoSmallOrderRecurrences
public import MathlibExt.NumberTheory.LeonardoLogBalanced
public import MathlibExt.NumberTheory.LeonardoPointwiseLogBehavior
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import MathlibExt.NumberTheory.GenLeonardo
public import MathlibExt.NumberTheory.LeonardoPAuxiliaryRelation
public import MathlibExt.NumberTheory.LeonardoPAuxiliaryConvolution
public import MathlibExt.NumberTheory.LeonardoPAuxiliarySums
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPFibonacciSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply
public import MathlibExt.NumberTheory.LeonardoPLeonardoPKHonsberger
public import MathlibExt.NumberTheory.LeonardoPStrideSum
public import MathlibExt.NumberTheory.GenLeonardoGenLeonardoBinomialAlternating
public import MathlibExt.NumberTheory.GenLeonardoEqLeonardoPKOne
public import MathlibExt.NumberTheory.GenLeonardoRecurrence
public import MathlibExt.NumberTheory.GenLeonardoEvenBinomial
public import MathlibExt.NumberTheory.GenLeonardoGenLeonardoBinomialSteps

/-!
# Hyper-Leonardo numbers

Statements from Elen Viviani Pereira Spreafico and Paula Maria Machado Cruz Catarino,
*A Note on Hyper-Leonardo Numbers*, INTEGERS 26 (2026), Article A48. The statement
`hyperLeonardo_convex` is proved in `MathlibExt.NumberTheory.HyperLeonardoHyperLeonardoConvex`.

The Leonardo numbers are `genLeonardo 1` (`Le₀ = Le₁ = 1`, `Le_{n+2} = Le_{n+1} + Le_n + 1`).
The hyper-Leonardo numbers are their iterated partial sums,
`Le^{(0)}_n = Le_n` and `Le^{(r)}_n = ∑_{k=0}^{n} Le^{(r-1)}_k`; the hyper-Fibonacci numbers
`F^{(r)}_n` are the iterated partial sums of `Nat.fib`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Recurrence for the hyper-Leonardo numbers.** For every natural number $r$, the
hyper-Leonardo numbers $Le^{(r)}_n$ of order $r$ satisfy $Le^{(r)}_0 = 1$, $Le^{(r)}_1 = r + 1$
and, for every natural number $n \ge 2$,
$Le^{(r)}_n = r + Le^{(r)}_{n-1} + Le^{(r)}_{n-2} + \binom{n+r-2}{r} +
\sum_{j=1}^{r-1} j \binom{n+r-2-j}{r-j}$.

Source: Elen Viviani Pereira Spreafico and Paula Maria Machado Cruz Catarino, *A Note on
Hyper-Leonardo Numbers*, INTEGERS 26 (2026), Article A48, Proposition 2
(`integers-2026-A48-prop-2`). -/
public theorem_wanted hyperLeonardo_recurrence (r : ℕ) :
    (∀ n, hyperLeonardo r (n + 2) = r + hyperLeonardo r (n + 1) + hyperLeonardo r n +
      ((n + r).choose r : ℕ) +
        ∑ j ∈ Finset.Ico 1 r, (j * (n + r - j).choose (r - j) : ℕ)) ∧
    hyperLeonardo r 0 = 1 ∧ hyperLeonardo r 1 = r + 1


end

end MetaMathlibExt
