/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.MergeSharpBound
import Batteries.Util.ProofWanted

/-!
# Attainment of the merge-sort comparison bound

The proved comparison bound includes arbitrary Boolean oracles. Attainment needs only
ordinary comparison of natural numbers. The standard worst-case construction puts
alternating ranks in the two input halves and repeats that construction in each half.

## References

- P. Flajolet and M. Golin, *Mellin transforms and asymptotics: the mergesort recurrence*,
  Acta Informatica 31 (1994), pp. 673–696, especially pp. 675 and 678,
  <https://algo.inria.fr/flajolet/Publications/FlGo94.pdf>. Their merge proceeds from the
  large end; here the query program merges from the small end.
-/

namespace Cslib.Query

/-- For every length `n` there is a permutation of the ranks `0, …, n - 1` on which
ordinary natural-number merge sort makes exactly `mergeSortComparisonBound n` queries.

Source: Flajolet and Golin, Theorem 1 and its proof (p. 678); their merge takes from the
large end, while this query program takes from the small end. -/
theorem_wanted exists_mergeSort_countQueries_eq_sharp (n : ℕ) :
    ∃ xs : List ℕ, xs.Perm (List.range n) ∧
      (mergeSort xs).countQueries (fun | .le x y => decide (x ≤ y)) =
        mergeSortComparisonBound n

end Cslib.Query
