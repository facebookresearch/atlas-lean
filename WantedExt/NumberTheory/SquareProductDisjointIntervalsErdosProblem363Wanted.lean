/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Square products of disjoint blocks of consecutive integers (Erdős Problem 363)

Erdős Problem 363: are there only finitely many collections of disjoint intervals `I₁, …, Iₙ` of
integers with `|Iᵢ| ≥ 4` such that `∏ᵢ ∏_{m ∈ Iᵢ} m` is a square?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsOfSizesRefuted

@[expose] public section

namespace MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006839 (`EP-363`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Intervals consist of positive integers (an interval containing `0` has product `0`, a square).
Collections are lists of `Finset.Icc` intervals. `finitelyManySquareIntervalProducts` states the
claim for each fixed number `n` of intervals, with every size at least `4` and otherwise free.
`finitelyManySquareIntervalProductsOfSizes` also fixes the sizes `k₁, …, kₙ ≥ 4`, as in the
formal-conjectures statement `ErdosProblems/363.lean` (equivalent, with positivity of the intervals
built into the predicate; no code imported; without fixing the number of intervals and their sizes,
finiteness already fails by a result of Skałba). The fixed-count claim implies the fixed-size one,
since the collections of sizes `ks` have `ks.length` intervals of at least `4` elements each, so
refuting the fixed-size claim is the stronger result.
-/

/--
Resolved false: Ulas's infinitely many collections of four disjoint blocks of four consecutive
positive integers with a square product all consist of four intervals of at least `4` elements. This
follows from `finitelyManySquareIntervalProductsOfSizes_refuted`, the stronger statement. Source:
T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363; resolution: M. Ulas,
On products of disjoint blocks of consecutive integers, Enseign. Math. (2) (2005), 331-334.
-/
public theorem_wanted finitelyManySquareIntervalProducts_refuted :
    ¬ finitelyManySquareIntervalProducts

end MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted
