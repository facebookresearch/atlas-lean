/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363FinitelyManySquareIntervalProductsOfSizesRefuted

/-!
# Infinitely many square products of disjoint blocks of consecutive integers

Erdős Problem 363 asks whether only finitely many collections of disjoint intervals of integers,
each with at least `4` elements, have a square product. The answer is no even when the number of
intervals is fixed: a collection with prescribed sizes `k₁, …, kₙ ≥ 4` has `n` intervals of at least
`4` elements each, so the refutation of the fixed-size assertion refutes the fixed-count one.

## Main results

* `finitelyManySquareIntervalProducts_refuted`: for some number of intervals, infinitely many
  collections of disjoint intervals of at least `4` positive integers have a square product.

## References

* T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363.
* M. Ulas, On products of disjoint blocks of consecutive integers, Enseign. Math. (2) (2005),
  331–334 (as recorded on the problem page; not consulted).
-/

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
**Infinitely many square products of disjoint blocks of consecutive integers.**

This is the statement that it is not the case that for every $n$, only finitely many lists of $n$
pairwise disjoint intervals of positive integers, each with at least $4$ elements, have
$\prod_i \prod_{m \in I_i} m$ a perfect square. It is the negation of [Erdős Problem 363 (square
products of disjoint blocks of consecutive integers)](finitely-many-square-interval-products.md),
the statement recorded as a proposition. The Erdős Problems page for Problem 363 states "This is
false: Ulas [Ul05] has proved there are infinitely many solutions when $n=4$ or $n\geq 6$ and
$\lvert I_i\rvert=4$ for $1\leq i\leq n$", and records that Bauer and Bennett proved the same for
$n=3$ and $n=5$ with blocks of size $4$, and that Bennett and Van Luijk found infinitely many
solutions for $n\geq 5$ with blocks of size $5$ (page read 10 December 2026, in a stored copy of 28
November 2026).

Source: T. F. Bloom, Erdős Problems, Problem #363, https://www.erdosproblems.com/363 (read 10
December 2026, in a stored copy of 28 November 2026); M. Ulas, On products of disjoint blocks of
consecutive integers, Enseign. Math. (2) (2005), 331–334; M. Bauer and M. A. Bennett, On a question
of Erdős and Graham, Enseign. Math. (2) (2007), 259–264.
-/
public theorem finitelyManySquareIntervalProducts_refuted :
    ¬ finitelyManySquareIntervalProducts := by
  intro h
  apply finitelyManySquareIntervalProductsOfSizes_refuted
  intro ks hks
  apply (h ks.length).subset
  intro S hS
  have hc := congrArg List.length hS.2.2.1
  refine ⟨by simpa using hc, ?_, hS.1, hS.2.1, rfl, hS.2.2.2⟩
  intro I hI
  apply hks I.card
  rw [← hS.2.2.1]
  exact List.mem_map.mpr ⟨I, hI, rfl⟩

end MathlibExt.NumberTheory.SquareProductDisjointIntervalsErdosProblem363Wanted
