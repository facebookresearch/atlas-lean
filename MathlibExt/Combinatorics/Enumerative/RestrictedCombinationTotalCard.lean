/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RestrictedCombinations

/-!
# Counting restricted subsets by cardinality

For a finite set of forbidden natural-number differences and a natural number `n`,
the total across all subset sizes can be computed by filtering the powerset of `{1, …, n}`.
-/
