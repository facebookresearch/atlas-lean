/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sort.Counting
public import CSLibExt.Algorithms.Lean.Sort.Radix
public import CSLibExt.Algorithms.Lean.Selection.MedianOfMedians
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Bounds

/-!
# Sorting and selection audit

Correctness and cost results for merge sort, counting sort, radix sort and median-of-medians
selection, each in its provider's charged model. Importing this module brings all of them into
scope. The four `TimeM` upper bounds bound the total charge of one run, summed over all recursive
calls; no worst-case functional, expected cost or machine time is claimed.

The results are cited from the imported modules, not restated:

* Merge sort (`Cslib.Algorithms.Lean.TimeM.mergeSort`, over a linearly ordered type, one `TimeM`
  tick per order comparison): `mergeSort_correct` says that the output is sorted by `≤` and is a
  permutation of the input, and `mergeSort_time` bounds the charge on a list of length `n` by
  `n * Nat.clog 2 n`.
* Counting sort (keys in `Fin k`; one unit per counter initialization, key evaluation, counter
  read, counter write and output write): `countingSort_correct` says that the output is sorted by
  key, is a permutation of the input, and keeps the input order of the records with each key, and
  `countingSort_time` bounds the charge on `n` records by `7 * n + 3 * k`.
* Radix sort (base `b` with `2 ≤ b`, `d` digits per record, each pass charged as a counting sort
  with `b` keys): `radixSort_correct` says that the output is sorted by digit vector, is a
  permutation of the input, keeps the input order of the records with equal digit vectors, and is
  sorted by the base-`b` number the digits spell; `radixSort_time` bounds the charge on `n` records
  by `d * (7 * n + 3 * b)`.
* Median-of-medians selection (over a linearly ordered type, one `TimeM` tick per order
  comparison, ranks zero based with duplicates kept): if selection of rank `k` in a list returns
  `some x`, `medianOfMedians_correct` says that `x` is in the list, at most `k` entries are smaller
  than `x`, and more than `k` entries are at most `x`. `medianOfMedians_exists` gives such a result
  for every `k` below the length; for larger `k`, including the empty list, selection returns
  `none`. `medianOfMedians_time` bounds the charge on a list of length `n` by `80 * n`, for every
  `k`.
* `Cslib.Query.clog_factorial_le_mul_clog`: `Nat.clog 2 n! ≤ n * Nat.clog 2 n` for every `n`.

A lower bound for merge sort is stated in another cost model. Over an infinite element type,
`Cslib.Query.mergeSort_lowerBound` says that for every `n` some list of length at most `n` and
some comparison oracle make the query version `Cslib.Query.mergeSort` ask at least
`Nat.clog 2 n!` comparison queries. That count is in the `FreeM` query model, not in `TimeM`
ticks, and no bridge between the two models is supplied here.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  4th ed., MIT Press, 2022, Section 8.2 (counting sort) and Section 8.3 (radix sort).
* MIT 6.046J *Design and Analysis of Algorithms*, Spring 2015, Lecture 2
  (median-of-medians selection).
-/
