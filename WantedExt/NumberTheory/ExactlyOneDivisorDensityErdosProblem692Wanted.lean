/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Unimodality of the density of integers with one divisor in an interval (Erdős Problem 692)

Erdős Problem 692: let `δ₁(n, m)` be the density of the set of integers with exactly one divisor in
`(n, m)`. Is `δ₁(n, m)` unimodular for `m > n + 1` (i.e. increases until some `m` then decreases
thereafter)? For fixed `n`, where does `δ₁(n, m)` achieve its maximum?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.NumberTheory.ExactlyOneDivisorDensity

@[expose] public section

namespace MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #692, https://www.erdosproblems.com/692 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006981 (`EP-692`), dataset ulamai/UnsolvedMath v1.8.0.

`(n, m)` is the open interval `{n + 1, …, m - 1}`. `δ₁(n, m)` is the natural density, the limit
(`Filter.limUnder`) of the proportion of `x < N` in the set, which exists because the set is
periodic on the positive integers modulo `lcm(n + 1, …, m - 1)`. Unimodal on `m ≥ n + 2` means
weakly increasing up to some index and weakly decreasing from it on. The first question is stated
for every `n ≥ 1` and refuted. Cambie's positive case `n = 1` is proved in
`MathlibExt.NumberTheory.ExactlyOneDivisorDensity` as `exactlyOneDivisorDensityAntitoneAtOne_holds`
and re-exported here; the location of the maximum (second question) is not formalized.
-/

end MathlibExt.NumberTheory.ExactlyOneDivisorDensityErdosProblem692Wanted
