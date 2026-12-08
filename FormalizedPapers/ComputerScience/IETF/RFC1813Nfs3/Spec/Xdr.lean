/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude

/-!
# XDR (RFC 4506)

Encoders for the XDR types the NFS slice uses, and decoders that accept exactly the
encoders' output: §4.2 unsigned integers, §4.3-4.4 enumerations with nonnegative values
and booleans, §4.5 unsigned hyper integers, §4.9 fixed-length opaque data, §4.10
variable-length opaque data, §4.11 strings, §4.13 variable-length arrays of unsigned
integers and §4.19 optional data. Signed integers and signed hyper integers (§4.1, §4.5)
share these layouts but are out of scope; every enumeration in the slice is nonnegative.
A string is encoded as §4.10 opaque data; its ASCII content restriction is not modeled,
so strings are byte strings here (as NFS file names are in practice).

Encoders are total on `Nat` and emit the RFC encoding only within the declared widths
(values below 2^32 or 2^64, lengths below 2^32 and within any declared maximum); every
theorem relating an encoder to a decoder states those bounds.

The RFC defines encodings; it does not say how a decoder treats bytes no encoder emits
(nonzero padding, a boolean other than 0 or 1, a length above the declared maximum).
The decoders here reject them, so a decoder that accepts more is a lenient choice, not
an error (`EdenNfs.Relation.Xdr` records each one).
-/

namespace EdenNfs.Spec

/-- §4.2 unsigned integer, for `v < 2^32`. -/
def encUInt (v : Nat) : Bytes := be32 v

/-- §4.5 unsigned hyper integer, for `v < 2^64`. -/
def encHyper (v : Nat) : Bytes := be64 v

/-- §4.4: `bool` is `enum { FALSE = 0, TRUE = 1 }`. -/
def encBool (b : Bool) : Bytes := be32 (if b then 1 else 0)

/-- §4.9: `n` data bytes followed by `pad n` zero bytes. -/
def encFixed (d : Bytes) : Bytes := d ++ zeros (pad d.length)

/-- §4.10, §4.11: the length as an unsigned integer, then the bytes as in §4.9 (for fewer
than 2^32 bytes). -/
def encVar (d : Bytes) : Bytes := be32 d.length ++ encFixed d

/-- §4.13 variable-length array of unsigned integers: the count, then each element. -/
def encUIntArray (xs : List Nat) : Bytes := be32 xs.length ++ xs.flatMap be32

/-- §4.19 optional data: a boolean, then the data when it is present. -/
def encOptional {α : Type} (enc : α → Bytes) : Option α → Bytes
  | none => encBool false
  | some a => encBool true ++ enc a

/-- §4.4: only 0 and 1 are booleans. -/
def decBool (bs : Bytes) : Option (Bool × Bytes) :=
  match rd32 bs with
  | some (0, r) => some (false, r)
  | some (1, r) => some (true, r)
  | _ => none

/-- §4.3: an enumeration decodes only to a value its declaration assigns. -/
def decEnum (valid : Nat → Bool) (bs : Bytes) : Option (Nat × Bytes) :=
  match rd32 bs with
  | some (v, r) => if valid v then some (v, r) else none
  | none => none

theorem decEnum_eq_some {valid : Nat → Bool} {bs r : Bytes} {v : Nat}
    (h : decEnum valid bs = some (v, r)) : rd32 bs = some (v, r) ∧ valid v = true := by
  unfold decEnum at h
  split at h
  · rename_i v' r' h1
    split at h
    · rename_i hv
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨h1, hv⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem decEnum_some {valid : Nat → Bool} {bs r : Bytes} {v : Nat}
    (h : rd32 bs = some (v, r)) (hv : valid v = true) : decEnum valid bs = some (v, r) := by
  simp [decEnum, h, hv]

/-- §4.9 `opaque identifier[n]`: `n` bytes and `pad n` zero bytes. -/
def decFixed (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  match split? n bs with
  | some (d, r) =>
    match split? (pad n) r with
    | some (p, r') => if p = zeros (pad n) then some (d, r') else none
    | none => none
  | none => none

/-- §4.10 `opaque identifier<m>` and §4.11 `string identifier<m>`: a length of at most
`m`, then the bytes as in §4.9. For `<>`, `m` is `2^32 - 1`. -/
def decVar (m : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  match rd32 bs with
  | some (n, r) => if n ≤ m then decFixed n r else none
  | none => none

/-- `count` unsigned integers. -/
def decUInts : Nat → Bytes → Option (List Nat × Bytes)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match rd32 bs with
    | some (v, r) =>
      match decUInts k r with
      | some (vs, r') => some (v :: vs, r')
      | none => none
    | none => none

/-- §4.13 `unsigned int identifier<m>`. -/
def decUIntArray (m : Nat) (bs : Bytes) : Option (List Nat × Bytes) :=
  match rd32 bs with
  | some (n, r) => if n ≤ m then decUInts n r else none
  | none => none

/-- §4.19 optional data. -/
def decOptional {α : Type} (dec : Bytes → Option (α × Bytes)) (bs : Bytes) :
    Option (Option α × Bytes) :=
  match decBool bs with
  | some (false, r) => some (none, r)
  | some (true, r) =>
    match dec r with
    | some (a, r') => some (some a, r')
    | none => none
  | none => none

/-! ## Encoded lengths -/

theorem encFixed_length (d : Bytes) : (encFixed d).length = roundUp d.length := by
  simp [encFixed, zeros, roundUp]

theorem encVar_length (d : Bytes) : (encVar d).length = 4 + roundUp d.length := by
  simp [encVar, encFixed_length, be32_length]

/-- §3: every opaque encoding is a whole number of 4-byte units. -/
theorem encVar_length_mod (d : Bytes) : (encVar d).length % 4 = 0 := by
  rw [encVar_length]; have := roundUp_mod_four d.length; omega

/-! ## Decoders accept exactly the encodings -/

theorem decFixed_encFixed (d r : Bytes) : decFixed d.length (encFixed d ++ r) = some (d, r) := by
  have hz : (zeros (pad d.length)).length = pad d.length := by simp [zeros]
  simp [decFixed, encFixed, split?_append, split?_append_of hz]

theorem decFixed_eq_some {n : Nat} {bs d r : Bytes} (h : decFixed n bs = some (d, r)) :
    bs = encFixed d ++ r ∧ d.length = n := by
  unfold decFixed at h
  split at h
  · rename_i d' r1 h1
    split at h
    · rename_i p r2 h2
      split at h
      · rename_i hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, hl⟩ := split?_eq_some h1
        obtain ⟨rfl, -⟩ := split?_eq_some h2
        subst hp hl
        simp [encFixed]
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem decVar_encVar {m : Nat} (d r : Bytes) (hm : d.length ≤ m) (h32 : d.length < 2 ^ 32) :
    decVar m (encVar d ++ r) = some (d, r) := by
  simp only [decVar, encVar, List.append_assoc, rd32_be32 h32, hm, ite_true, decFixed_encFixed]

theorem decVar_eq_some {m : Nat} {bs d r : Bytes} (h : decVar m bs = some (d, r)) :
    bs = encVar d ++ r ∧ d.length ≤ m := by
  unfold decVar at h
  split at h
  · rename_i n r1 h1
    split at h
    · rename_i hn
      obtain ⟨rfl, rfl⟩ := decFixed_eq_some h
      exact ⟨by rw [rd32_eq_some h1]; simp [encVar], hn⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem decBool_encBool (b : Bool) (r : Bytes) : decBool (encBool b ++ r) = some (b, r) := by
  cases b <;> simp [decBool, encBool, rd32_be32]

theorem decBool_eq_some {bs r : Bytes} {b : Bool} (h : decBool bs = some (b, r)) :
    bs = encBool b ++ r := by
  unfold decBool at h
  split at h
  · rename_i r1 h1; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [encBool, rd32_eq_some h1]
  · rename_i r1 h1; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [encBool, rd32_eq_some h1]
  · exact absurd h (by simp)

theorem decUInts_encode (xs : List Nat) (hx : ∀ x ∈ xs, x < 2 ^ 32) (r : Bytes) :
    decUInts xs.length (xs.flatMap be32 ++ r) = some (xs, r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx0 := hx x (by simp)
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decUInts, rd32_be32 hx0]
    rw [ih (fun y hy => hx y (by simp [hy]))]

theorem decUIntArray_encUIntArray {m : Nat} (xs : List Nat) (hx : ∀ x ∈ xs, x < 2 ^ 32)
    (hm : xs.length ≤ m) (h32 : xs.length < 2 ^ 32) (r : Bytes) :
    decUIntArray m (encUIntArray xs ++ r) = some (xs, r) := by
  simp only [decUIntArray, encUIntArray, List.append_assoc, rd32_be32 h32, hm, ite_true,
    decUInts_encode xs hx]

end EdenNfs.Spec
