/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Bytes
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Utf8

/-!
# RFC 8949 reference: heads, well-formedness, the generic data model, deterministic encoding

* `readHead`: §3, the initial byte and the argument (Appendix C's head processing).
* `wf`, `wellFormed`: Appendix C `well_formed` / `well_formed_indefinite`, transcribed.
* `Item`, `parseTok`, `decode`: the generic data model of §2–§3 (indefinite-length strings are
  the concatenation of their chunks, §3.2.3).
* `textValid`: §3.1/§5.3.1 validity of text strings, valid UTF-8 chunk by chunk (§3.2.3).
* `Head.shortest`, `det`, `isDet`: the core deterministic encoding requirements of §4.2.1.
* `encodeHead`: the preferred (shortest) head of §4.1 / §4.2.1, for major types 0 to 6.

Every walk carries a `fuel` bound so that recursion is structural. `Res.fuel` is never a verdict
about the input: only `ok` and `fail` are. The entry points pass `length + 1`, which is one more
than the number of bytes any walk can consume. The RFC examples check that every one of the 94
Appendix F.1 inputs returns `fail` rather than `fuel`; the other examples go through the `Bool`
and `Option` entry points, which report `fuel` as a refusal, so read those as "not accepted"
rather than "refused".
-/

namespace Cbor

/-- Encoded CBOR: a list of octets. -/
abbrev Bytes := List UInt8

/-- Outcome of a fuelled walk. `fail` is a genuine failure (`fail()` in Appendix C, or a
`take(n)` with fewer than `n` bytes left); `fuel` means the recursion bound ran out and says
nothing about the input. -/
inductive Res (α : Type) where
  | ok (a : α)
  | fail
  | fuel
deriving DecidableEq, Repr

/-- Map the success value of a `Res`. -/
def Res.map {α β : Type} (g : α → β) : Res α → Res β
  | .ok a => .ok (g a)
  | .fail => .fail
  | .fuel => .fuel

/-- The head of a data item (§3): major type `mt` (the high 3 bits of the initial byte),
additional information `ai` (the low 5 bits) and the argument `arg`: `ai` itself below 24, the
following 1, 2, 4 or 8 bytes in network byte order for 24 to 27, and 0 for 31 (no argument). -/
structure Head where
  /-- The major type, the high 3 bits of the initial byte. -/
  mt : Nat
  /-- The additional information, the low 5 bits of the initial byte. -/
  ai : Nat
  /-- The argument. -/
  arg : Nat
deriving DecidableEq, Repr

/-- §3: the head of an item whose initial byte has major type `mt` and additional information
`ai`, from the bytes after that byte. Additional information 28, 29 and 30 is not well-formed,
and neither is a head that the input ends inside (Appendix F.1, "End of input in a head"). -/
def readHeadBody (mt ai : Nat) (rest : Bytes) : Option (Head × Bytes) :=
  if ai < 24 then some (⟨mt, ai, ai⟩, rest)
  else if ai < 28 then
    match EdenNfs.split? (2 ^ (ai - 24)) rest with
    | some (a, r) => some (⟨mt, ai, Stun.be a⟩, r)
    | none => none
  else if ai = 31 then some (⟨mt, 31, 0⟩, rest) else none

/-- §3: read one head: the initial byte's major type and additional information, then the
argument. -/
def readHead : Bytes → Option (Head × Bytes)
  | [] => none
  | ib :: rest => readHeadBody (ib.toNat / 32) (ib.toNat % 32) rest

/-! ## Appendix C: well-formedness -/

/-- What Appendix C `well_formed` returns: the major type of a definite-length item, 99 for an
indefinite-length item, and −1 for a "break" stop code (only when `breakable` is set). -/
inductive Code where
  | definite (mt : Nat)
  | indefinite
  | brk
deriving DecidableEq, Repr

/-- `for (i = 0; i < n; i++) well_formed();`, with `item` the non-breakable walk. -/
def wfCount (item : Bytes → Res (Code × Bytes)) : Nat → Bytes → Res Bytes
  | 0, bs => .ok bs
  | n + 1, bs =>
    match item bs with
    | .ok (_, r) => wfCount item n r
    | .fail => .fail
    | .fuel => .fuel

/-- `while ((it = well_formed(true)) != -1) body(it);`, with at most `c` iterations. -/
def wfUntilBreak (item : Bytes → Res (Code × Bytes)) (body : Code → Bytes → Res Bytes) :
    Nat → Bytes → Res Bytes
  | 0, _ => .fuel
  | c + 1, bs =>
    match item bs with
    | .ok (.brk, r) => .ok r
    | .ok (.definite m, r) =>
      match body (.definite m) r with
      | .ok r' => wfUntilBreak item body c r'
      | .fail => .fail
      | .fuel => .fuel
    | .ok (.indefinite, r) =>
      match body .indefinite r with
      | .ok r' => wfUntilBreak item body c r'
      | .fail => .fail
      | .fuel => .fuel
    | .fail => .fail
    | .fuel => .fuel

/-- Appendix C `well_formed(breakable)` together with `well_formed_indefinite(mt, breakable)`.
Returns the code and the bytes after the item. -/
def wf : Nat → Bool → Bytes → Res (Code × Bytes)
  | 0, _, _ => .fuel
  | f + 1, breakable, bs =>
    match readHead bs with
    | none => .fail
    | some (h, rest) =>
      if h.ai = 31 then
        if h.mt = 2 ∨ h.mt = 3 then
          (wfUntilBreak (wf f true)
            (fun it r => if it = .definite h.mt then .ok r else .fail) f rest).map
            (fun r => (.indefinite, r))
        else if h.mt = 4 then
          (wfUntilBreak (wf f true) (fun _ r => .ok r) f rest).map (fun r => (.indefinite, r))
        else if h.mt = 5 then
          (wfUntilBreak (wf f true) (fun _ r => (wf f false r).map Prod.snd) f rest).map
            (fun r => (.indefinite, r))
        else if h.mt = 7 then (if breakable then .ok (.brk, rest) else .fail)
        else .fail
      else if h.mt = 2 ∨ h.mt = 3 then
        match EdenNfs.split? h.arg rest with
        | some (_, r) => .ok (.definite h.mt, r)
        | none => .fail
      else if h.mt = 4 then (wfCount (wf f false) h.arg rest).map (fun r => (.definite 4, r))
      else if h.mt = 5 then
        (wfCount (wf f false) (2 * h.arg) rest).map (fun r => (.definite 5, r))
      else if h.mt = 6 then (wf f false rest).map (fun p => (.definite 6, p.2))
      else if h.mt = 7 ∧ h.ai = 24 ∧ h.arg < 32 then .fail
      else .ok (.definite h.mt, rest)

/-- Appendix C: `bs` is one well-formed data item when `well_formed()` does not fail and no
bytes are left (§3: remaining bytes mean the input is not a single well-formed item). -/
def wellFormed (bs : Bytes) : Bool :=
  match wf (bs.length + 1) false bs with
  | .ok (_, []) => true
  | _ => false

/-! ## The generic data model (§2, §3) -/

/-- A decoded data item. `nint n` is the integer `-1 - n` (major type 1). Text strings keep their
octets: invalid UTF-8 is well-formed but invalid (§3.1, §5.3.1). Floats keep their width in bytes
(2, 4 or 8) and their bits; their numeric value is not modeled. Maps keep their entries in
encoded order: `Item` is the syntax tree a decoder reads, so two encodings of one map that
differ only in entry order are different `Item`s, although the generic data model's maps are
unordered (§2). -/
inductive Item where
  | uint (n : Nat)
  | nint (n : Nat)
  | bytes (b : Bytes)
  | text (b : Bytes)
  | array (xs : List Item)
  | map (kvs : List (Item × Item))
  | tag (n : Nat) (x : Item)
  | simple (n : Nat)
  | float (width : Nat) (bits : Nat)
deriving Repr

mutual
/-- Structural equality on decoded items, for tests. -/
def Item.beq : Item → Item → Bool
  | .uint a, .uint b => decide (a = b)
  | .nint a, .nint b => decide (a = b)
  | .bytes a, .bytes b => decide (a = b)
  | .text a, .text b => decide (a = b)
  | .array xs, .array ys => Item.beqList xs ys
  | .map a, .map b => Item.beqPairs a b
  | .tag n x, .tag m y => decide (n = m) && Item.beq x y
  | .simple a, .simple b => decide (a = b)
  | .float w1 b1, .float w2 b2 => decide (w1 = w2) && decide (b1 = b2)
  | _, _ => false

/-- `Item.beq` on arrays. -/
def Item.beqList : List Item → List Item → Bool
  | [], [] => true
  | x :: xs, y :: ys => Item.beq x y && Item.beqList xs ys
  | _, _ => false

/-- `Item.beq` on map entries, in order. -/
def Item.beqPairs : List (Item × Item) → List (Item × Item) → Bool
  | [], [] => true
  | (k, x) :: xs, (k', y) :: ys => Item.beq k k' && Item.beq x y && Item.beqPairs xs ys
  | _, _ => false
end

instance : BEq Item := ⟨Item.beq⟩

/-- One step of the decoder: a data item (with whether its own head was definite-length) or a
"break" stop code. -/
inductive Tok where
  | brk
  | item (x : Item) (definite : Bool)
deriving Repr

/-- A token where a data item is required: a "break" there is not well-formed (§3.2.1). -/
def itemOf (tok : Bytes → Res (Tok × Bytes)) (bs : Bytes) : Res (Item × Bytes) :=
  match tok bs with
  | .ok (.item x _, r) => .ok (x, r)
  | .ok (.brk, _) => .fail
  | .fail => .fail
  | .fuel => .fuel

/-- `n` consecutive data items. -/
def parseCount (item : Bytes → Res (Item × Bytes)) : Nat → Bytes → Res (List Item × Bytes)
  | 0, bs => .ok ([], bs)
  | n + 1, bs =>
    match item bs with
    | .ok (x, r) =>
      match parseCount item n r with
      | .ok (xs, r') => .ok (x :: xs, r')
      | .fail => .fail
      | .fuel => .fuel
    | .fail => .fail
    | .fuel => .fuel

/-- `n` consecutive key/value pairs. -/
def parsePairs (item : Bytes → Res (Item × Bytes)) : Nat → Bytes → Res (List (Item × Item) × Bytes)
  | 0, bs => .ok ([], bs)
  | n + 1, bs =>
    match item bs with
    | .ok (k, r) =>
      match item r with
      | .ok (v, r') =>
        match parsePairs item n r' with
        | .ok (kvs, r'') => .ok ((k, v) :: kvs, r'')
        | .fail => .fail
        | .fuel => .fuel
      | .fail => .fail
      | .fuel => .fuel
    | .fail => .fail
    | .fuel => .fuel

/-- The definite-length string of major type `mt` (2 or 3) inside a token, if it is one. -/
def chunkOf (mt : Nat) : Tok → Option Bytes
  | .item (.bytes b) true => if mt = 2 then some b else none
  | .item (.text b) true => if mt = 3 then some b else none
  | _ => none

/-- §3.2.3: the chunks of an indefinite-length string up to the "break", concatenated. Every
chunk must be a definite-length string of the same major type. At most `c` chunks. -/
def parseChunks (tok : Bytes → Res (Tok × Bytes)) (mt : Nat) : Nat → Bytes → Res (Bytes × Bytes)
  | 0, _ => .fuel
  | c + 1, bs =>
    match tok bs with
    | .ok (.brk, r) => .ok ([], r)
    | .ok (t, r) =>
      match chunkOf mt t with
      | some b =>
        match parseChunks tok mt c r with
        | .ok (b', r') => .ok (b ++ b', r')
        | .fail => .fail
        | .fuel => .fuel
      | none => .fail
    | .fail => .fail
    | .fuel => .fuel

/-- §3.2.2: the items of an indefinite-length array up to the "break". At most `c` items. -/
def parseArrayIndef (tok : Bytes → Res (Tok × Bytes)) : Nat → Bytes → Res (List Item × Bytes)
  | 0, _ => .fuel
  | c + 1, bs =>
    match tok bs with
    | .ok (.brk, r) => .ok ([], r)
    | .ok (.item x _, r) =>
      match parseArrayIndef tok c r with
      | .ok (xs, r') => .ok (x :: xs, r')
      | .fail => .fail
      | .fuel => .fuel
    | .fail => .fail
    | .fuel => .fuel

/-- §3.2.2: the pairs of an indefinite-length map up to the "break"; a "break" in a value
position is not well-formed. At most `c` pairs. -/
def parseMapIndef (tok : Bytes → Res (Tok × Bytes)) :
    Nat → Bytes → Res (List (Item × Item) × Bytes)
  | 0, _ => .fuel
  | c + 1, bs =>
    match tok bs with
    | .ok (.brk, r) => .ok ([], r)
    | .ok (.item k _, r) =>
      match itemOf tok r with
      | .ok (v, r') =>
        match parseMapIndef tok c r' with
        | .ok (kvs, r'') => .ok ((k, v) :: kvs, r'')
        | .fail => .fail
        | .fuel => .fuel
      | .fail => .fail
      | .fuel => .fuel
    | .fail => .fail
    | .fuel => .fuel

/-- The generic decoder: one token (a data item or a "break"), and the bytes after it. -/
def parseTok : Nat → Bytes → Res (Tok × Bytes)
  | 0, _ => .fuel
  | f + 1, bs =>
    match readHead bs with
    | none => .fail
    | some (h, rest) =>
      if h.ai = 31 then
        if h.mt = 2 ∨ h.mt = 3 then
          (parseChunks (parseTok f) h.mt f rest).map fun p =>
            (.item (if h.mt = 2 then .bytes p.1 else .text p.1) false, p.2)
        else if h.mt = 4 then
          (parseArrayIndef (parseTok f) f rest).map fun p => (.item (.array p.1) false, p.2)
        else if h.mt = 5 then
          (parseMapIndef (parseTok f) f rest).map fun p => (.item (.map p.1) false, p.2)
        else if h.mt = 7 then .ok (.brk, rest)
        else .fail
      else if h.mt = 0 then .ok (.item (.uint h.arg) true, rest)
      else if h.mt = 1 then .ok (.item (.nint h.arg) true, rest)
      else if h.mt = 2 ∨ h.mt = 3 then
        match EdenNfs.split? h.arg rest with
        | some (b, r) => .ok (.item (if h.mt = 2 then .bytes b else .text b) true, r)
        | none => .fail
      else if h.mt = 4 then
        (parseCount (itemOf (parseTok f)) h.arg rest).map fun p => (.item (.array p.1) true, p.2)
      else if h.mt = 5 then
        (parsePairs (itemOf (parseTok f)) h.arg rest).map fun p => (.item (.map p.1) true, p.2)
      else if h.mt = 6 then
        (itemOf (parseTok f) rest).map fun p => (.item (.tag h.arg p.1) true, p.2)
      else if h.ai < 24 then .ok (.item (.simple h.ai) true, rest)
      else if h.ai = 24 then (if h.arg < 32 then .fail else .ok (.item (.simple h.arg) true, rest))
      else .ok (.item (.float (2 ^ (h.ai - 24)) h.arg) true, rest)

/-- Decode exactly one data item. -/
def decode (bs : Bytes) : Option Item :=
  match itemOf (parseTok (bs.length + 1)) bs with
  | .ok (x, []) => some x
  | _ => none

/-! ## §3.1, §3.2.3 and §5.3.1: text strings must be valid UTF-8 -/

/-- `n` consecutive items, each checked by `item`. -/
def textOkCount (item : Bytes → Res Bytes) : Nat → Bytes → Res Bytes
  | 0, bs => .ok bs
  | n + 1, bs =>
    match item bs with
    | .ok r => textOkCount item n r
    | .fail => .fail
    | .fuel => .fuel

/-- Items up to the "break" stop code `ff`, at most `c` of them, each checked by `item`. -/
def textOkUntilBreak (item : Bytes → Res Bytes) : Nat → Bytes → Res Bytes
  | 0, _ => .fuel
  | c + 1, bs =>
    if bs.head? = some 0xff then .ok bs.tail
    else
      match item bs with
      | .ok r => textOkUntilBreak item c r
      | .fail => .fail
      | .fuel => .fuel

/-- One item whose text strings are valid UTF-8 (RFC 3629): every definite-length text string
(major type 3), and each chunk of an indefinite-length text string on its own, since §3.2.3 makes
the whole string invalid when one chunk is (a code point cannot be split between chunks). This is
why validity is read from the encoding: `decode` concatenates the chunks. Returns the bytes after
the item; well-formedness is left to `wf`, which `textValid` adds. -/
def textOk : Nat → Bytes → Res Bytes
  | 0, _ => .fuel
  | f + 1, bs =>
    match readHead bs with
    | none => .fail
    | some (h, rest) =>
      if h.ai = 31 then
        if h.mt = 2 ∨ h.mt = 3 ∨ h.mt = 4 ∨ h.mt = 5 then textOkUntilBreak (textOk f) f rest
        else .fail
      else if h.mt = 2 ∨ h.mt = 3 then
        match EdenNfs.split? h.arg rest with
        | some (b, r) => if h.mt = 3 ∧ StructuredFields.utf8Valid b = false then .fail else .ok r
        | none => .fail
      else if h.mt = 4 then textOkCount (textOk f) h.arg rest
      else if h.mt = 5 then textOkCount (textOk f) (2 * h.arg) rest
      else if h.mt = 6 then textOk f rest
      else .ok rest

/-- §3.1, §5.3.1: `bs` is one well-formed data item in which every text string, chunk by chunk, is
valid UTF-8. The other basic validity rule, unique map keys (§5.6), and tag validity (§5.3.2) are
not checked. -/
def textValid (bs : Bytes) : Bool :=
  wellFormed bs &&
    match textOk (bs.length + 1) bs with
    | .ok [] => true
    | _ => false

/-! ## §4.1 and §4.2.1: preferred serialization and core deterministic encoding -/

/-- §4.2.1: the argument of an integer, a length or a tag number (major types 0 to 6) is as short
as possible: 0–23 in the initial byte, then the narrowest of 1, 2, 4 or 8 following bytes that
holds it. Always false for major type 7, which this rule does not cover: a simple value below 32
has no two-byte form (§3.3), and a float's preferred width is the shortest that preserves its
value, not the narrowest that holds its bit pattern (§4.1; `det` takes that rule as the parameter
`floatOk`). -/
def Head.shortest (h : Head) : Bool :=
  h.mt < 7 && (h.ai < 24 || (h.ai = 24 && 24 ≤ h.arg) || (h.ai = 25 && 256 ≤ h.arg) ||
    (h.ai = 26 && 65536 ≤ h.arg) || (h.ai = 27 && 4294967296 ≤ h.arg))

/-- `n` deterministically encoded items. -/
def detCount (item : Bytes → Res Bytes) : Nat → Bytes → Res Bytes
  | 0, bs => .ok bs
  | n + 1, bs =>
    match item bs with
    | .ok r => detCount item n r
    | .fail => .fail
    | .fuel => .fuel

/-- The bytes one item occupies: the prefix of `bs` before `rest`. -/
def consumed (bs rest : Bytes) : Bytes := bs.take (bs.length - rest.length)

/-- `n` deterministically encoded pairs whose keys strictly increase in the bytewise
lexicographic order of their encodings (§4.2.1). `prev` is the previous key's encoding. Strict
order also rules out duplicate keys, which §5.6 makes invalid. -/
def detPairs (item : Bytes → Res Bytes) : Option Bytes → Nat → Bytes → Res Bytes
  | _, 0, bs => .ok bs
  | prev, n + 1, bs =>
    match item bs with
    | .ok r =>
      if (match prev with | some p => decide (p < consumed bs r) | none => true) then
        match item r with
        | .ok r' => detPairs item (some (consumed bs r)) n r'
        | .fail => .fail
        | .fuel => .fuel
      else .fail
    | .fail => .fail
    | .fuel => .fuel

/-- §4.2.1, core deterministic encoding requirements, as a walk: well-formed, shortest
arguments, no indefinite-length items, strictly sorted map keys. Floating-point values must use
the shortest form that preserves the value; IEEE 754 conversions are not modeled here, so
`floatOk width bits` is a parameter. Returns the bytes after the item. -/
def det (floatOk : Nat → Nat → Bool) : Nat → Bytes → Res Bytes
  | 0, _ => .fuel
  | f + 1, bs =>
    match readHead bs with
    | none => .fail
    | some (h, rest) =>
      if h.ai = 31 then .fail
      else if h.mt = 7 then
        if h.ai < 24 then .ok rest
        else if h.ai = 24 then (if h.arg < 32 then .fail else .ok rest)
        else if floatOk (2 ^ (h.ai - 24)) h.arg then .ok rest
        else .fail
      else if !h.shortest then .fail
      else if h.mt = 2 ∨ h.mt = 3 then
        match EdenNfs.split? h.arg rest with
        | some (_, r) => .ok r
        | none => .fail
      else if h.mt = 4 then detCount (det floatOk f) h.arg rest
      else if h.mt = 5 then detPairs (det floatOk f) none h.arg rest
      else if h.mt = 6 then det floatOk f rest
      else .ok rest

/-- `bs` is exactly one data item in core deterministic encoding. -/
def isDet (floatOk : Nat → Nat → Bool) (bs : Bytes) : Bool :=
  match det floatOk (bs.length + 1) bs with
  | .ok [] => true
  | _ => false

/-- `k` bytes holding `n` in network byte order (the low `8 k` bits of `n`). -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k) :: beBytes k n

/-- §4.1: the preferred (shortest) head of major type `mt` with argument `n < 2^64`, for the
argument-bearing major types 0 to 6. Major type 7 picks its width otherwise: a simple value
below 32 has no two-byte form (§3.3), and a float's width follows its value. -/
def encodeHead (mt n : Nat) : Bytes :=
  if n < 24 then [UInt8.ofNat (mt * 32 + n)]
  else if n < 256 then [UInt8.ofNat (mt * 32 + 24), UInt8.ofNat n]
  else if n < 65536 then UInt8.ofNat (mt * 32 + 25) :: beBytes 2 n
  else if n < 4294967296 then UInt8.ofNat (mt * 32 + 26) :: beBytes 4 n
  else UInt8.ofNat (mt * 32 + 27) :: beBytes 8 n

/-- RFC 7049 §3.9 "Canonical CBOR" key order, kept by RFC 8949 §4.2.3 as length-first core
deterministic encoding: shorter encodings first, then bytewise. -/
def lengthFirstLt (a b : Bytes) : Bool :=
  a.length < b.length || (a.length = b.length && decide (a < b))

end Cbor
