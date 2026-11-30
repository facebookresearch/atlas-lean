/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Reciprocal sums of sets with distinct subset sums (Erdős Problem 350)

Erdős Problem 350: if `A ⊆ ℕ` is a finite set all of whose subset sums are distinct, is `∑_{n ∈ A}
1/n < 2`?
-/

module

public import MathlibExt.NumberTheory.DistinctSubsetSumsReciprocal
