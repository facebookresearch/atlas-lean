/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Tactic.IntervalCases
public import MathlibExt.NumberTheory.AscFactorialBounds
public import MathlibExt.NumberTheory.ComplementarySequences
public import MathlibExt.NumberTheory.ComplementarySequencesInterleaveNear
public import MathlibExt.NumberTheory.ComplementarySequencesPolygonalShift
public import MathlibExt.NumberTheory.ComplementarySequencesNthNonCenteredPolygonal
public import MathlibExt.NumberTheory.ComplementarySequencesInterleaveFar
public import MathlibExt.NumberTheory.ComplementarySequencesPyramidal
public import MathlibExt.NumberTheory.ComplementarySequencesPolygonalRound
public import MathlibExt.NumberTheory.ComplementarySequencesPyramidalSmall
public import MathlibExt.NumberTheory.NonSecondPentagonal
public import MathlibExt.NumberTheory.ComplementarySequencesPolygonalRoundShift
public import MathlibExt.NumberTheory.ComplementarySequencesNthNonSumPow
public import MathlibExt.NumberTheory.ComplementarySequencesNthNonSimplex

/-!
# Algorithms for complementary sequences (wanted statements)

For a sequence `f : ℕ → ℕ` read on the indices `m ≥ 1` (the paper's `f_{¬P}`), the
complementary sequence `f_P` lists the positive integers that are not values `f m`,
`m ≥ 1`. The paper computes its `n`-th term from the counting function
`C_{¬P}(x) = #{m ≥ 1 : f m ≤ x}` or from an easily inverted interleaving function, and
derives closed formulas for the complements of polygonal, second polygonal, centered
polygonal, pyramidal, sum-of-powers and simplex numbers. The theorem
`nth_nonCenteredPolygonal` is proved in
`MathlibExt.NumberTheory.ComplementarySequencesNthNonCenteredPolygonal`.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95.
-/

namespace MetaMathlibExt

@[expose] public section

end

end MetaMathlibExt
