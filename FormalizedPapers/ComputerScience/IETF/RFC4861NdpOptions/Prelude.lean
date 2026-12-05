/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Shared octet helpers

Octet strings are `List UInt8`; lengths and indices are `Nat`.
-/

namespace NdpOptions

/-- An octet string. -/
abbrev Bytes := List UInt8

/-- `n` octets of `bs` starting at offset `a` (fewer if `bs` is shorter). -/
def slice (bs : Bytes) (a n : Nat) : Bytes := (bs.drop a).take n

/-- Split off exactly `n` octets in one pass, consuming the input: `some (front, back)` when
the list holds at least `n` octets. Tail-recursive; `acc` holds the front reversed. -/
def splitExact : Nat → Bytes → Bytes → Option (Bytes × Bytes)
  | 0, acc, l => some (acc.reverse, l)
  | _ + 1, _, [] => none
  | n + 1, acc, b :: l => splitExact n (b :: acc) l

/-- `splitExact` splits off exactly the first `n` octets. -/
theorem splitExact_eq (n : Nat) (acc l : Bytes) :
    splitExact n acc l =
      if n ≤ l.length then some (acc.reverse ++ l.take n, l.drop n) else none := by
  induction n generalizing acc l with
  | zero => simp [splitExact]
  | succ n ih =>
    cases l with
    | nil => simp [splitExact]
    | cons b l => simp [splitExact, ih]

theorem slice_length (bs : Bytes) (a n : Nat) :
    (slice bs a n).length = min n (bs.length - a) := by
  simp [slice, List.length_take, List.length_drop]

end NdpOptions
