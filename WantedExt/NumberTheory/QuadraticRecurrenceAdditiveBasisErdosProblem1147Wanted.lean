/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Quadratic recurrence sets as additive bases of order 2 (Erdős Problem 1147)

Erdős Problem 1147: let `α > 0` be irrational. Is `A = {n ≥ 1 : ‖α n²‖ < 1 / log n}`, with `‖·‖` the
distance to the nearest integer, an additive basis of order `2`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.Additive.Basis
public import MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasis

@[expose] public section

namespace MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasisErdosProblem1147Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1147, https://www.erdosproblems.com/1147 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30007188 (`EP-1147`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The question is read for every irrational `α > 0`; additive basis of order `2` means asymptotic
basis (`Set.IsAsymptoticAddBasisOfOrder 2`: all large integers are sums of two elements). `n = 1` is
excluded since `1 / log 1` is undefined. Compared with the formal-conjectures statement
`ErdosProblems/1147.lean` (equivalent; no code imported).
-/

end MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasisErdosProblem1147Wanted
