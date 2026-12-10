/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.PellLucasNumber
public import MathlibExt.NumberTheory.FibonacciCompanionCompositionSum
public import MathlibExt.NumberTheory.GibonacciCompositionSum
public import MathlibExt.NumberTheory.GibonacciNumber
public import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence
public import MathlibExt.NumberTheory.PellPellLucasCompositionSumsSqrtTwo
public import MathlibExt.NumberTheory.FibonacciPellCompositionSums
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesCompositionSumSuccMulTwoZpow
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesFibJacobsthalPellCompositionSums
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesOresmeToeplitzHessenbergDetFormulas
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesGibonacciMulAddEqCompositionSum
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesFibMulAddEqToeplitzHessenbergDetIff
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesFibLucasAddEqCompositionSum
public import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesGibonacciMulAddEqToeplitzHessenbergDetIff

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

/-! Sums `∑_{α} m_n(α) a_1^{α_1} ⋯ a_n^{α_n}` over `α_1 + 2α_2 + ⋯ + nα_n = n`, with
`m_n(α)` the multinomial coefficient of `(α_1, …, α_n)`, are written below as sums over
the compositions of `n` of the product of `a` over the parts, which is the same number. -/





end

end MetaMathlibExt
