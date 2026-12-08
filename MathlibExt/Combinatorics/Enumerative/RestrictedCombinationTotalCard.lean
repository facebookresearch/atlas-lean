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

namespace MetaMathlibExt

/-- **Computing the total number of restricted combinations.** For a finite set `Q` of natural
numbers and a natural number `n`, `restrictedCombinationTotal Q n` is the cardinality of the
family of subsets of `{1, …, n}` in which no two distinct elements differ by an element of `Q`. -/
public theorem restrictedCombinationTotal_eq_card_filter (Q : Finset ℕ) (n : ℕ) :
    restrictedCombinationTotal Q n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a < b → b - a ∉ Q)).card := by
  unfold restrictedCombinationTotal
  simpa using sum_restrictedCombinationCount_mul Q n (fun _ => (1 : ℕ))

end MetaMathlibExt
