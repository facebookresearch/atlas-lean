/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.QuadraticIrrationalCFClassification
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistence
public import MathlibExt.NumberTheory.SymmetricContinuantParity
public import MathlibExt.NumberTheory.SymmetricConvergentDenParity
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceHalfOneAddSqrtPeriodicCFObstructionCountOfOdd
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfOdd
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistenceSqrtPeriodicCFObstructionCountOfEven

/-!
# Nonexistence of continued fractions of `√d` with a given symmetric period

Statements from Jun Ho Lee, *Nonexistence of the Continued Fraction of a Quadratic
Irrational Number with a Given Sequence*, INTEGERS 26 (2026), Article A69.

For a symmetric sequence of positive integers `a₁, …, a_{l-1}` the paper characterizes,
through the parity of convergent denominators, when some `√d` has the continued fraction
`[a₀; a₁, …, a_{l-1}, 2a₀]` with that period, and counts the parity patterns of
`(a₁, …, a_{⌊l/2⌋})` for which no such `d` exists.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
