/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSum
public import MathlibExt.NumberTheory.GeneralizedSylvester
public import MathlibExt.NumberTheory.MillinSeries
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumExistsTailEqPseudoGreedyExpansion
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumEventuallyPseudoGreedyGapEqZero
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumEventuallySylvester
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumSylvester
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumEqRoundInvRemainderAdd
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumConjectureEquivalence
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumCountableExceptions
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumPseudoGreedyExpansionRationalStructure

/-!
# Reciprocal sums of doubly exponential sequences

This module re-exports the proved statement
`MetaMathlibExt.pseudoGreedyExpansion_rational_structure`
from `MathlibExt.NumberTheory.DoublyExponentialReciprocalSumPseudoGreedyExpansionRationalStructure`,
along with its other imports, for results from Junnosuke Koizumi, *Irrationality of the
Reciprocal Sum of Doubly Exponential Sequences*, INTEGERS 26 (2026), Article A28
(arXiv:2504.05933). Sequences are indexed from `0` (the paper's `a₁` is `a 0`), the
nearest-integer function `⌊x⌉ = ⌊x + 1/2⌋` is written out, and "for `n ≫ 0`" is
`∀ᶠ n in atTop`. The Sylvester sequence is `Nat.generalizedSylvester 1` (`2, 3, 7, 43, …`),
and the paper's `F_(2^n)` is `Nat.fib (2 ^ (n + 1))` after the index shift.
-/
