/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

open scoped BigOperators

namespace Cslib.Query

/-- Merging nonempty lists takes at most the sum of their lengths minus one comparison.
Top-down merge sort has a comparison budget `M`, zero at lengths zero and one, satisfying
the balanced-halves recurrence. At every positive length, `M` is the sum of the ceiling
binary logarithms and has the stated closed form.

The query bounds hold for every oracle, including inconsistent comparison answers.
Sortedness is unnecessary for counting queries, so the merge bound is stated for arbitrary
nonempty lists, including the sorted inputs in the source. The split has contiguous halves
of lengths `(n + 1) / 2` and `n / 2`. Natural subtraction in the closed form
is performed after adding one.

Source: P. Flajolet and M. Golin, "Mellin transforms and asymptotics: the mergesort
recurrence", Acta Informatica 31 (1994), pp. 673–696: p. 675 for the merge cost and
recurrence; p. 678, Theorem 1 and its proof, for the exact sum.
<https://algo.inria.fr/flajolet/Publications/FlGo94.pdf> -/
theorem_wanted mergeSort_countQueries_le_sharp_and_exact :
    (∀ (α : Type) (oracle : {ι : Type} → LEQuery α ι → ι) (xs ys : List α),
      1 ≤ xs.length → 1 ≤ ys.length →
        (merge xs ys).countQueries oracle ≤ xs.length + ys.length - 1) ∧
    ∃ M : ℕ → ℕ,
      M 0 = 0 ∧
      M 1 = 0 ∧
      (∀ n : ℕ, 2 ≤ n →
        M n = M ((n + 1) / 2) + M (n / 2) + (n - 1)) ∧
      (∀ (α : Type) (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α),
        (mergeSort xs).countQueries oracle ≤ M xs.length) ∧
      (∀ n : ℕ, 1 ≤ n →
        M n = (∑ k ∈ Finset.range n, Nat.clog 2 (k + 1)) ∧
        M n = n * Nat.clog 2 n + 1 - 2 ^ Nat.clog 2 n)

end Cslib.Query
