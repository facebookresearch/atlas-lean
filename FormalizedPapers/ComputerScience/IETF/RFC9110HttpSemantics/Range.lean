/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9110HttpSemantics.Text

/-!
# Byte ranges and Content-Range (RFC 9110 §14.1, §14.1.1, §14.1.2, §14.4)

Positions are unbounded `Nat`s: §14.1.2 requires recipients to "anticipate potentially large
decimal numerals and prevent parsing errors due to integer conversion overflows", so the
specification itself never overflows. Range units are case-insensitive (§14.1).
-/

set_option autoImplicit false

namespace HttpSemantics

open Rfc9111Cache

/-- `range-unit = token`, compared case-insensitively with "bytes" (§14.1). -/
def isBytesUnit (u : List Char) : Bool := eqIgnoreCase u ['b', 'y', 't', 'e', 's']

/-- A `range-spec` of the bytes unit (§14.1.1): `int-range` with an optional `last-pos`, or a
`suffix-range`. Bytes ranges do not use `other-range` (§14.1.2). -/
inductive ByteRangeSpec where
  | int (first : Nat) (last : Option Nat)
  | suffix (length : Nat)
  deriving DecidableEq, Repr

/-- §14.1.1: an int-range is invalid if `last-pos` is present and less than `first-pos`. -/
def ByteRangeSpec.valid : ByteRangeSpec → Bool
  | .int first (some last) => first ≤ last
  | .int _ none => true
  | .suffix _ => true

/-- §14.1.2: satisfiable for a GET of a representation of length `len`: an int-range whose
`first-pos` is below `len`, or a suffix-range with a non-zero length. -/
def ByteRangeSpec.satisfiable (len : Nat) : ByteRangeSpec → Bool
  | .int first _ => first < len
  | .suffix n => 0 < n

/-- §14.1.2: the inclusive byte offsets selected from representation data of length `len`, the
length of the encoded octets when a content coding applies (§14.1.2). A missing
or too-large `last-pos` is replaced by `len - 1`; a suffix longer than the representation selects
all of it. `none` when unsatisfiable, and for a zero-length representation, which has no byte
offsets (§14.2 lets a server ignore Range there; §14.1.2 still calls a non-zero suffix-range
satisfiable). -/
def ByteRangeSpec.resolve (len : Nat) (r : ByteRangeSpec) : Option (Nat × Nat) :=
  if r.valid ∧ r.satisfiable len ∧ 0 < len then
    match r with
    | .int first none => some (first, len - 1)
    | .int first (some last) => some (first, min last (len - 1))
    | .suffix n => some (len - min n len, len - 1)
  else none

/-- A resolved range lies inside the representation and is non-empty. -/
theorem ByteRangeSpec.resolve_bounds {len : Nat} {r : ByteRangeSpec} {a b : Nat}
    (h : r.resolve len = some (a, b)) : a ≤ b ∧ b < len := by
  unfold resolve at h
  split at h
  · rename_i hv
    rcases hv with ⟨hv, hs, hlen⟩
    match r, hv, hs, h with
    | .int first none, _, hs, h =>
      simp only [satisfiable, decide_eq_true_eq] at hs
      cases h; exact ⟨by omega, by omega⟩
    | .int first (some last), hv, hs, h =>
      simp only [valid, satisfiable, decide_eq_true_eq] at hv hs
      cases h; exact ⟨by omega, by omega⟩
    | .suffix n, _, hs, h =>
      simp only [satisfiable, decide_eq_true_eq] at hs
      cases h
      exact ⟨by omega, by omega⟩
  · cases h

/-- Parse a `range-spec` of the bytes unit; `other-range` is not defined for bytes. -/
def parseByteRangeSpec? (s : List Char) : Option ByteRangeSpec :=
  match splitOn '-' s with
  | [[], n] => if isDigits n then some (.suffix (decimal n)) else none
  | [f, []] => if isDigits f then some (.int (decimal f) none) else none
  | [f, l] => if isDigits f ∧ isDigits l then some (.int (decimal f) (some (decimal l))) else none
  | _ => none

/-- §14.2 `Range = ranges-specifier`, `ranges-specifier = range-unit "=" OWS range-set` (as
corrected by verified erratum 7306),
`range-set = 1#range-spec`, for the bytes unit. `none` when invalid, including a range-spec that
§14.1.1 declares invalid; at least one non-empty element is required (§5.6.1.2). -/
def parseRange? (v : List Char) : Option (List ByteRangeSpec) :=
  match splitOn '=' v with
  | [u, set] =>
    if isBytesUnit u then
      let elems := ((splitOn ',' set).map trimOWS).filter (fun e => !e.isEmpty)
      if elems.isEmpty then none
      else match elems.mapM parseByteRangeSpec? with
        | some rs => if rs.all ByteRangeSpec.valid then some rs else none
        | none => none
    else none
  | _ => none

/-- §14.1.1: a valid ranges-specifier is satisfiable iff some range-spec is. -/
def rangesSatisfiable (len : Nat) (rs : List ByteRangeSpec) : Bool := rs.any (·.satisfiable len)

/-- A parsed Content-Range (§14.4): `range-resp` with an optional complete length (`none` for
"*"), or `unsatisfied-range`. -/
inductive ContentRange where
  | resp (first last : Nat) (complete : Option Nat)
  | unsatisfied (complete : Nat)
  deriving DecidableEq, Repr

/-- §14.4: "A Content-Range field value is invalid if it contains a range-resp that has a
last-pos value less than its first-pos value, or a complete-length value less than or equal to
its last-pos value." -/
def ContentRange.valid : ContentRange → Bool
  | .resp first last none => first ≤ last
  | .resp first last (some len) => first ≤ last && last < len
  | .unsatisfied _ => true

/-- §14.4 `Content-Range = range-unit SP ( range-resp / unsatisfied-range )` for the bytes unit,
with `range-resp = incl-range "/" ( complete-length / "*" )`,
`incl-range = first-pos "-" last-pos` and `unsatisfied-range = "*/" complete-length`. Returns the
grammatical parse; validity is `ContentRange.valid`. -/
def parseContentRange? (v : List Char) : Option ContentRange :=
  match splitOn ' ' v with
  | [u, rest] =>
    if isBytesUnit u then
      match splitOn '/' rest with
      | [['*'], len] => if isDigits len then some (.unsatisfied (decimal len)) else none
      | [r, len] =>
        match splitOn '-' r with
        | [f, l] =>
          if isDigits f ∧ isDigits l then
            if len = ['*'] then some (.resp (decimal f) (decimal l) none)
            else if isDigits len then some (.resp (decimal f) (decimal l) (some (decimal len)))
            else none
          else none
        | _ => none
      | _ => none
    else none
  | _ => none

/-- A valid range-resp with a known complete length describes bytes inside the representation. -/
theorem ContentRange.valid_resp_bounds {f l n : Nat}
    (h : (ContentRange.resp f l (some n)).valid = true) : f ≤ l ∧ l < n ∧ l - f + 1 ≤ n := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by omega, by omega, by omega⟩

end HttpSemantics
