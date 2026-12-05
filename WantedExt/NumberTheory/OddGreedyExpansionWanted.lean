/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rational numbers with two-term odd greedy expansion

Statements from Joel Louwsma and Joseph Martino,
"Rational Numbers with Two-Term Odd Greedy Expansion",
*INTEGERS* 25 (2025), Article A46
(<https://math.colgate.edu/~integers/vol25.html>).

The odd greedy expansion of a positive rational is its
greedy Egyptian expansion using only odd denominators;
its first denominator is the odd greedy choice
`MetaMathlibExt.IsOddGreedyChoice` (shared with the odd
greedy expansion termination conjecture). Lemma 2's
characterization was verified against this definition
for `n, d < 60`. Theorem 3 and Corollary 5 were checked
by brute force against the odd greedy algorithm for
reduced fractions with numerator at most 30 and
denominator at most 1500.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.OddGreedyChoice
public import MathlibExt.NumberTheory.OddGreedyExpansion
public import MathlibExt.NumberTheory.OddGreedyExpansionReduced
public import MathlibExt.NumberTheory.OddGreedyExpansionTwoTerms

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.OddGreedyExpansionWanted



end MathlibExt.NumberTheory.OddGreedyExpansionWanted
