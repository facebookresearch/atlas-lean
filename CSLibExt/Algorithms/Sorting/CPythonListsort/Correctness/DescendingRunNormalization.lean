/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib

-- Preserve the imported development's original implicit type binders.
set_option autoImplicit true

/-!
# Pure normalization algebra for descending natural runs

During `count_run`, the most recent comparator-equivalence block is reversed
before scanning continues.  At the end the whole descending prefix is
reversed.  These list identities isolate that double-reversal bookkeeping from
the executable array proof.
-/

namespace CPythonListsort

namespace DescendingRunSpec

/-- Reverse the final `tailLength` entries of a scanned descending prefix. -/
def reverseSuffix (xs : List α) (tailLength : Nat) : List α :=
  xs.take (xs.length - tailLength) ++
    (xs.drop (xs.length - tailLength)).reverse

/-- The list operation `normalize xs tailLength`: the last `tailLength` entries of `xs`
in their original order, followed by the reversal of the earlier entries (so `xs`
unchanged when `tailLength ≥ xs.length`). In `count_run`'s descending scan,
`tailLength` is the length of the final comparator-equivalence block. That the result is
sorted and a stable permutation is not a property of this definition; it is carried by
the fields of `DescendingRunSpec.Invariant` for scan states. -/
def normalize (xs : List α) (tailLength : Nat) : List α :=
  xs.drop (xs.length - tailLength) ++
    (xs.take (xs.length - tailLength)).reverse

/-- Normalization is exactly whole-prefix reversal after reversing the final
equivalence block. -/
theorem normalize_eq_reverse_reverseSuffix (xs : List α)
    (tailLength : Nat) :
    normalize xs tailLength = (reverseSuffix xs tailLength).reverse := by
  simp [normalize, reverseSuffix, List.reverse_append]

/-- If `tailLength ≤ xs.length`, the first `tailLength` entries of
`normalize xs tailLength` are exactly the last `tailLength` entries of `xs`, in their
original order. -/
theorem normalize_take_eq_suffix (xs : List α) (tailLength : Nat)
    (htail : tailLength ≤ xs.length) :
    (normalize xs tailLength).take tailLength =
      xs.drop (xs.length - tailLength) := by
  have hlength :
      (xs.drop (xs.length - tailLength)).length = tailLength := by
    simp
    omega
  simp [normalize, hlength]

/-- If `tailLength ≤ xs.length`, dropping the first `tailLength` entries of
`normalize xs tailLength` leaves the reversal of the first `xs.length - tailLength`
entries of `xs`. -/
theorem normalize_drop_eq_reverse_prefix (xs : List α)
    (tailLength : Nat) (htail : tailLength ≤ xs.length) :
    (normalize xs tailLength).drop tailLength =
      (xs.take (xs.length - tailLength)).reverse := by
  have hlength :
      (xs.drop (xs.length - tailLength)).length = tailLength := by
    simp
    omega
  simp [normalize, hlength]

/-- If `tailLength ≤ xs.length`, appending `x` to `xs` and extending the tail length by
one inserts `x` into `normalize xs tailLength` immediately after its first `tailLength`
entries (the existing tail block) and before the reversed earlier prefix. -/
theorem normalize_append_equivalent (xs : List α) (x : α)
    (tailLength : Nat) (htail : tailLength ≤ xs.length) :
    normalize (xs ++ [x]) (tailLength + 1) =
      (normalize xs tailLength).take tailLength ++ [x] ++
        (normalize xs tailLength).drop tailLength := by
  rw [normalize_take_eq_suffix xs tailLength htail,
    normalize_drop_eq_reverse_prefix xs tailLength htail]
  simp only [normalize, List.length_append, List.length_singleton]
  have hsub : xs.length + 1 - (tailLength + 1) =
      xs.length - tailLength := by
    omega
  rw [hsub]
  rw [List.drop_append_of_le_length
    (by omega : xs.length - tailLength ≤ xs.length)]
  rw [List.take_append_of_le_length
    (by omega : xs.length - tailLength ≤ xs.length)]

/-- Closing the current tail block with `reverseSuffix xs tailLength` and then appending
`x` as a new one-entry tail prepends `x` to `normalize xs tailLength`. This is the list
identity behind the scan step for a strictly smaller entry; it carries no ordering
hypothesis. -/
theorem normalize_after_strict (xs : List α) (x : α)
    (tailLength : Nat) :
    normalize (reverseSuffix xs tailLength ++ [x]) 1 =
      x :: normalize xs tailLength := by
  have hlength : (reverseSuffix xs tailLength).length = xs.length := by
    simp [reverseSuffix]
  simp only [normalize, List.length_append, List.length_singleton, hlength]
  have hsub : xs.length + 1 - 1 = xs.length := by
    omega
  rw [hsub]
  rw [List.drop_append_of_le_length (by simp [hlength])]
  rw [List.take_append_of_le_length (by simp [hlength])]
  have hdrop : (reverseSuffix xs tailLength).drop xs.length = [] := by
    rw [← hlength]
    simp
  have htake :
      (reverseSuffix xs tailLength).take xs.length =
        reverseSuffix xs tailLength := by
    rw [← hlength]
    simp
  rw [hdrop, htake]
  simp [reverseSuffix, List.reverse_append]

end DescendingRunSpec

end CPythonListsort
