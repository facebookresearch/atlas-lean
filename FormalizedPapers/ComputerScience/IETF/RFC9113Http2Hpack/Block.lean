/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/HPACKDecoder.cpp`, `proxygen/lib/http/codec/compress/HPACKDecoderBase.cpp` and `proxygen/lib/http/codec/compress/HPACKHeaderName.h` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Table

/-!
# HPACK header block decoding (RFC 7541 §3.2, §5.2, §6; RFC 9113 §4.3.1)

`Spec.decodeBlock` processes representations in order (§3.2). It accepts dynamic table size
updates only before the first field representation (§4.2), at most the protocol limit (§6.3),
and, after an acknowledged reduction, requires the block to start with one no larger than the
smallest maximum acknowledged since the last block (§4.2, RFC 9113 §4.3.1).
Integers use the implementation limits that §5.1 permits. Huffman decoding is a parameter:
`huff` returns `none` exactly on the §5.2 decoding errors.

`Model.decodeStreaming` transcribes `HPACKDecoder::decodeStreaming` and its helpers, including
the lowercasing of new literal names by `HPACKHeaderName`. The callback interface is replaced
by the returned header list; `HuffTree::decode` is a parameter
whose failure cannot be observed, because it always returns `true` (Huffman.cpp:91) and its
result is discarded (HPACKDecodeBuffer.cpp:96). `err_` starts at `NONE` for every block: the
codec makes any decoding error a connection error (HTTP2Codec.cpp:550-578), so a failed decoder
is never used again.
-/

set_option autoImplicit false

namespace ProxygenH2

attribute [local instance] ProxygenH2.decEqExcept

namespace Spec

/-- §5.2: an `H` flag, a 7-bit-prefix length, then that many octets. -/
def decodeString (lim : IntLimit) (huff : List UInt8 → Option (List UInt8)) (bs : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  match decodeIntLimited lim 7 bs with
  | some (len, rest) =>
    if len ≤ rest.length then
      if 128 ≤ (bs.headD 0).toNat then (huff (rest.take len)).map fun s => (s, rest.drop len)
      else some (rest.take len, rest.drop len)
    else none
  | none => none

/-- §6.2: a name, indexed with an `n`-bit prefix or literal after a zero index, then a value. -/
def decodeLiteral (lim : IntLimit) (huff : List UInt8 → Option (List UInt8)) (dyn : List Header)
    (n : Nat) (bs : List UInt8) : Option (Header × List UInt8) :=
  match decodeIntLimited lim n bs with
  | some (i, rest) =>
    if i = 0 then
      match decodeString lim huff rest with
      | some (name, rest') => (decodeString lim huff rest').map fun (v, r) => (⟨name, v⟩, r)
      | none => none
    else
      match lookup dyn i with
      | some e => (decodeString lim huff rest).map fun (v, r) => (⟨e.name, v⟩, r)
      | none => none
  | none => none

/-- Decoder state: the dynamic table, its maximum size, the protocol limit (the acknowledged
SETTINGS_HEADER_TABLE_SIZE, §6.3), and, when a limit below the maximum size has been
acknowledged since the last block, the smallest such limit. The next block must then start with
a size update no larger than it (§4.2, RFC 9113 §4.3.1). -/
structure Ctx where
  /-- The dynamic table, newest entry first. -/
  dyn : List Header
  /-- The dynamic table's maximum size, set by the last size update. -/
  cap : Nat
  /-- The protocol limit: the acknowledged SETTINGS_HEADER_TABLE_SIZE. -/
  limit : Nat
  /-- The smallest limit below `cap` acknowledged since the last block, if any; the next block
  must start with a size update no larger than it. -/
  pending : Option Nat

/-- Acknowledging SETTINGS_HEADER_TABLE_SIZE = `n` (RFC 9113 §4.3.1). Several changes between
blocks keep the smallest reduced maximum (§4.2). -/
def ack (n : Nat) (c : Ctx) : Ctx :=
  { c with limit := n, pending := if n < c.cap then some (min n (c.pending.getD n)) else c.pending }

/-- What a representation produced: a field line, or a size update. -/
inductive Out where
  | field (h : Header)
  | update

/-- One representation (§6.1–§6.3); `start` holds until the first field representation. -/
def step (lim : IntLimit) (huff : List UInt8 → Option (List UInt8)) (c : Ctx) (start : Bool)
    (bs : List UInt8) : Option (Out × Ctx × List UInt8) :=
  match bs with
  | [] => none
  | b :: _ =>
    if 32 ≤ b.toNat ∧ b.toNat < 64 then
      if start then
        match decodeIntLimited lim 5 bs with
        | some (n, rest) =>
          if n ≤ c.limit ∧ n ≤ c.pending.getD n then
            some (.update, { c with dyn := evictTo n c.dyn, cap := n, pending := none }, rest)
          else none
        | none => none
      else none
    else if c.pending.isSome then none
    else if 128 ≤ b.toNat then
      match decodeIntLimited lim 7 bs with
      | some (i, rest) => (lookup c.dyn i).map fun h => (.field h, c, rest)
      | none => none
    else if 64 ≤ b.toNat then
      (decodeLiteral lim huff c.dyn 6 bs).map fun (h, rest) =>
        (.field h, { c with dyn := insert c.cap h c.dyn }, rest)
    else (decodeLiteral lim huff c.dyn 4 bs).map fun (h, rest) => (.field h, c, rest)

theorem decodeString_length (lim : IntLimit) (huff : List UInt8 → Option (List UInt8))
    (bs : List UInt8) (s rest : List UInt8) (h : decodeString lim huff bs = some (s, rest)) :
    rest.length < bs.length := by
  unfold decodeString at h
  cases hd : decodeIntLimited lim 7 bs with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨len, r⟩ := p
    rw [hd] at h; dsimp only at h
    have := decodeIntLimited_length _ _ _ _ _ hd
    split at h
    · split at h
      · cases hh : huff (r.take len) <;> rw [hh] at h <;> simp at h
        obtain ⟨-, rfl⟩ := h; simp; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp; omega
    · cases h

theorem decodeLiteral_length (lim : IntLimit) (huff : List UInt8 → Option (List UInt8))
    (dyn : List Header) (n : Nat) (bs : List UInt8) (hd : Header) (rest : List UInt8)
    (h : decodeLiteral lim huff dyn n bs = some (hd, rest)) : rest.length < bs.length := by
  unfold decodeLiteral at h
  split at h
  · rename_i i r hi
    have h1 := decodeIntLimited_length _ _ _ _ _ hi
    split at h
    · split at h
      · rename_i name r' hn
        have h2 := decodeString_length _ _ _ _ _ hn
        cases hv : decodeString lim huff r' with
        | none => rw [hv] at h; cases h
        | some p => rw [hv] at h; simp at h; obtain ⟨-, rfl⟩ := h
                    have := decodeString_length _ _ _ _ _ hv; omega
      · cases h
    · split at h
      · cases hv : decodeString lim huff r with
        | none => rw [hv] at h; cases h
        | some p => rw [hv] at h; simp at h; obtain ⟨-, rfl⟩ := h
                    have := decodeString_length _ _ _ _ _ hv; omega
      · cases h
  · cases h

theorem step_length (lim : IntLimit) (huff : List UInt8 → Option (List UInt8)) (c : Ctx)
    (start : Bool) (bs : List UInt8) (o : Out) (c' : Ctx) (rest : List UInt8)
    (h : step lim huff c start bs = some (o, c', rest)) : rest.length < bs.length := by
  unfold step at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · rename_i n r hn; split at h
          · simp at h; obtain ⟨-, -, rfl⟩ := h; exact decodeIntLimited_length _ _ _ _ _ hn
          · cases h
        · cases h
      · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · rename_i i r hi
            cases hl : lookup c.dyn i with
            | none => rw [hl] at h; cases h
            | some x => rw [hl] at h; simp at h; obtain ⟨-, -, rfl⟩ := h
                        exact decodeIntLimited_length _ _ _ _ _ hi
          · cases h
        · split at h
          · cases hl : decodeLiteral lim huff c.dyn 6 _ with
            | none => rw [hl] at h; cases h
            | some x => rw [hl] at h; simp at h; obtain ⟨-, -, rfl⟩ := h
                        exact decodeLiteral_length _ _ _ _ _ _ _ hl
          · cases hl : decodeLiteral lim huff c.dyn 4 _ with
            | none => rw [hl] at h; cases h
            | some x => rw [hl] at h; simp at h; obtain ⟨-, -, rfl⟩ := h
                        exact decodeLiteral_length _ _ _ _ _ _ _ hl

/-- §3.2: decode a header block representation by representation. -/
def decodeBlock (lim : IntLimit) (huff : List UInt8 → Option (List UInt8)) (c : Ctx)
    (start : Bool) (bs : List UInt8) : Option (List Header × Ctx) :=
  match bs with
  | [] => if c.pending.isSome then none else some ([], c)
  | b :: bs' =>
    match _hs : step lim huff c start (b :: bs') with
    | some (.field hd, c', rest) =>
      (decodeBlock lim huff c' false rest).map fun (hs, c'') => (hd :: hs, c'')
    | some (.update, c', rest) => decodeBlock lim huff c' true rest
    | none => none
termination_by bs.length
decreasing_by all_goals exact step_length _ _ _ _ _ _ _ _ _hs

end Spec

namespace Model

/-- `HPACKHeader::realBytes()` (HPACKHeader.h:63-71). -/
def realBytes (h : Header) : UInt32 := UInt32.ofNat (min (h.name.length + h.value.length) (2 ^ 32 - 1))

/-- `HPACKDecodeBuffer::decodeLiteral(nbit = 7)` (HPACKDecodeBuffer.cpp:55-102); an empty
buffer fails in `decodeInteger` exactly as at line 58. -/
def decodeLiteral (maxLiteral : UInt32) (huff : List UInt8 → List UInt8) (bs : List UInt8) :
    Except DecodeError (List UInt8 × List UInt8) :=
  match decodeInteger 7 bs with
  | .error e => .error e
  | .ok (size, rest) =>
    if size > maxLiteral.toUInt64 then .error .literalTooLarge
    else if size.toNat > rest.length then .error .bufferUnderflow
    else .ok (if bs.headD 0 &&& 128 ≠ 0 then huff (rest.take size.toNat) else rest.take size.toNat,
      rest.drop size.toNat)

/-- `decodeIndexedHeader` (HPACKDecoder.cpp:104-123). `isValid` and `getHeader` take
`uint32_t`, so the decoded `uint64_t` index is truncated. -/
def decodeIndexed (t : Table) (bs : List UInt8) : Except DecodeError (Header × List UInt8) :=
  match decodeInteger 7 bs with
  | .error e => .error e
  | .ok (index, rest) =>
    if index = 0 ∨ decoderIsValid t index.toUInt32 = false then .error .invalidIndex
    else match getHeader t index.toUInt32 with
      | some h => .ok (h, rest)
      | none => .error .invalidIndex

/-- `folly::toLowerAscii`, which `HPACKHeaderName` applies to every new name
(HPACKHeaderName.h:138-150). -/
def lowerAscii (s : List UInt8) : List UInt8 := s.map fun b => if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- `decodeLiteralHeader` (HPACKDecoder.cpp:42-89), returning the header and `indexing`; a
literal name is lowercased (line 76). The caller has checked that `bs` is nonempty. -/
def decodeLiteralHeader (maxLiteral : UInt32) (huff : List UInt8 → List UInt8) (t : Table)
    (bs : List UInt8) : Except DecodeError (Header × Bool × List UInt8) :=
  let indexing : Bool := decide (bs.headD 0 &&& 0x40 ≠ 0)
  let name : Except DecodeError (List UInt8 × List UInt8) :=
    if bs.headD 0 &&& (if indexing then 0x3F else 0x0F) ≠ 0 then
      match decodeInteger (if indexing then 6 else 4) bs with
      | .error e => .error e
      | .ok (index, rest) =>
        if decoderIsValid t index.toUInt32 = false then .error .invalidIndex
        else match getHeader t index.toUInt32 with
          | some e => .ok (e.name, rest)
          | none => .error .invalidIndex
    else match decodeLiteral maxLiteral huff bs.tail with
      | .error e => .error e
      | .ok (n, rest) => .ok (lowerAscii n, rest)
  match name with
  | .error e => .error e
  | .ok (n, rest) =>
    match decodeLiteral maxLiteral huff rest with
    | .error e => .error e
    | .ok (v, rest') => .ok (⟨n, v⟩, indexing, rest')

/-- `handleTableSizeUpdate` (HPACKDecoderBase.cpp:65-85); `setCapacity`'s result is ignored. -/
def sizeUpdate (maxTable : UInt32) (t : Table) (bs : List UInt8) :
    Except DecodeError (Table × List UInt8) :=
  match decodeInteger 5 bs with
  | .error e => .error e
  | .ok (arg, rest) =>
    if arg > maxTable.toUInt64 then .error .invalidTableSize
    else .ok ((setCapacity arg.toUInt32 t).1, rest)

/-- `decodeHeader` (HPACKDecoder.cpp:133-147), with `table_.add` for incremental indexing
(lines 92-99); `none` marks a size update, which emits nothing. -/
def decodeHeader (maxTable maxLiteral : UInt32) (huff : List UInt8 → List UInt8) (t : Table)
    (bs : List UInt8) : Except DecodeError (Option Header × Table × List UInt8) :=
  match bs with
  | [] => .error .bufferUnderflow
  | b :: _ =>
    if b &&& 0x80 ≠ 0 then
      match decodeIndexed t bs with
      | .error e => .error e
      | .ok (h, rest) => .ok (some h, t, rest)
    else if b &&& 0x40 = 0 ∧ b &&& 0x20 ≠ 0 then
      match sizeUpdate maxTable t bs with
      | .error e => .error e
      | .ok (t', rest) => .ok (none, t', rest)
    else
      match decodeLiteralHeader maxLiteral huff t bs with
      | .error e => .error e
      | .ok (h, idx, rest) => .ok (some h, if idx then (add h t).1 else t, rest)

theorem decodeLiteral_length (maxLiteral : UInt32) (huff : List UInt8 → List UInt8)
    (bs s rest : List UInt8) (h : decodeLiteral maxLiteral huff bs = .ok (s, rest)) :
    rest.length < bs.length := by
  unfold decodeLiteral at h
  cases hd : decodeInteger 7 bs with
  | error e => rw [hd] at h; cases h
  | ok p =>
    obtain ⟨size, r⟩ := p
    rw [hd] at h; dsimp only at h
    have := (decodeInteger_suffix _ _ _ _ hd).2
    split at h; · cases h
    split at h; · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp; omega

private theorem indexName_length (t : Table) (n : Nat) (bs nm rest : List UInt8)
    (h : (match decodeInteger n bs with
      | .error e => .error e
      | .ok (index, rest) =>
        if decoderIsValid t index.toUInt32 = false then .error .invalidIndex
        else match getHeader t index.toUInt32 with
          | some e => .ok (e.name, rest)
          | none => .error .invalidIndex : Except DecodeError (List UInt8 × List UInt8)) = .ok (nm, rest)) :
    rest.length < bs.length := by
  cases hd : decodeInteger n bs with
  | error e => rw [hd] at h; cases h
  | ok p =>
    obtain ⟨idx, r⟩ := p
    rw [hd] at h; dsimp only at h
    split at h; · cases h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact (decodeInteger_suffix _ _ _ _ hd).2
    · cases h

private theorem name_length (c : Prop) [Decidable c] (t : Table) (n : Nat) (maxLiteral : UInt32)
    (huff : List UInt8 → List UInt8) (bs nm rest : List UInt8)
    (h : (if c then (match decodeInteger n bs with
      | .error e => .error e
      | .ok (index, rest) =>
        if decoderIsValid t index.toUInt32 = false then .error .invalidIndex
        else match getHeader t index.toUInt32 with
          | some e => .ok (e.name, rest)
          | none => .error .invalidIndex : Except DecodeError (List UInt8 × List UInt8))
      else match decodeLiteral maxLiteral huff bs.tail with
        | .error e => .error e
        | .ok (n, rest) => .ok (lowerAscii n, rest)) = .ok (nm, rest)) :
    rest.length < bs.length := by
  split at h
  · exact indexName_length t _ _ _ _ h
  · split at h
    · cases h
    · rename_i n' r' hl
      simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      have := decodeLiteral_length _ _ _ _ _ hl
      cases bs with
      | nil => simp at this
      | cons b tl => simp at this ⊢; omega

theorem decodeHeader_length (maxTable maxLiteral : UInt32) (huff : List UInt8 → List UInt8)
    (t : Table) (bs : List UInt8) (o : Option Header) (t' : Table) (rest : List UInt8)
    (h : decodeHeader maxTable maxLiteral huff t bs = .ok (o, t', rest)) :
    rest.length < bs.length := by
  unfold decodeHeader at h
  split at h; · cases h
  rename_i b tl
  split at h
  · cases hi : decodeIndexed t (b :: tl) with
    | error e => rw [hi] at h; cases h
    | ok p =>
      rw [hi] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      unfold decodeIndexed at hi
      cases hd : decodeInteger 7 (b :: tl) with
      | error e => rw [hd] at hi; cases hi
      | ok q =>
        rw [hd] at hi; dsimp only at hi
        split at hi; · cases hi
        split at hi
        · simp only [Except.ok.injEq] at hi; subst hi; exact (decodeInteger_suffix _ _ _ _ hd).2
        · cases hi
  split at h
  · cases hs : sizeUpdate maxTable t (b :: tl) with
    | error e => rw [hs] at h; cases h
    | ok p =>
      rw [hs] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      unfold sizeUpdate at hs
      cases hd : decodeInteger 5 (b :: tl) with
      | error e => rw [hd] at hs; cases hs
      | ok q =>
        rw [hd] at hs; dsimp only at hs
        split at hs; · cases hs
        simp only [Except.ok.injEq] at hs; subst hs; exact (decodeInteger_suffix _ _ _ _ hd).2
  · cases hl : decodeLiteralHeader maxLiteral huff t (b :: tl) with
    | error e => rw [hl] at h; cases h
    | ok p =>
      obtain ⟨hd', idx, r⟩ := p
      rw [hl] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h
      unfold decodeLiteralHeader at hl
      dsimp only at hl
      split at hl; · cases hl
      rename_i n r1 hn
      split at hl; · cases hl
      rename_i v r2 hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at hl; obtain ⟨-, -, rfl⟩ := hl
      have h2 := decodeLiteral_length _ _ _ _ _ hv
      suffices r1.length < (b :: tl).length by omega
      split at hn <;> exact name_length _ _ _ _ _ _ _ _ hn

/-- The `while (!hasError() && !dbuf.empty())` loop of `decodeStreaming` (HPACKDecoder.cpp:17-40):
`emittedSize` is a `uint32_t` compared against the `uint64_t` `maxUncompressed_`. -/
def streamLoop (maxTable : UInt32) (maxUncompressed : UInt64) (huff : List UInt8 → List UInt8)
    (t : Table) (emitted : UInt32) (acc : List Header) (bs : List UInt8) :
    Except DecodeError (List Header × Table) :=
  match bs with
  | [] => .ok (acc.reverse, t)
  | b :: bs' =>
    match hd : decodeHeader maxTable maxUncompressed.toUInt32 huff t (b :: bs') with
    | .error e => .error (if emitted.toUInt64 > maxUncompressed then .headersTooLarge else e)
    | .ok (out, t', rest) =>
      if (emitted + (out.map realBytes).getD 0).toUInt64 > maxUncompressed then .error .headersTooLarge
      else streamLoop maxTable maxUncompressed huff t' (emitted + (out.map realBytes).getD 0 + 2)
        ((out.map (· :: acc)).getD acc) rest
termination_by bs.length
decreasing_by exact decodeHeader_length _ _ _ _ _ _ _ _ hd

/-- `decodeStreaming(cursor, totalBytes, cb)`: `maxUncompressed_` also serves as the `uint32_t`
literal limit of the `HPACKDecodeBuffer` (line 20). -/
def decodeStreaming (maxTable : UInt32) (maxUncompressed : UInt64)
    (huff : List UInt8 → List UInt8) (t : Table) (bs : List UInt8) :
    Except DecodeError (List Header × Table) :=
  streamLoop maxTable maxUncompressed huff t 0 [] bs

/-- `setHeaderTableMaxSize` on a SETTINGS acknowledgment (HPACKDecoderBase.cpp:57-63,
HTTP2Codec.cpp:758-762): the table shrinks at once; no later size update is required. -/
def ackTableSize (maxSize : UInt32) (t : Table) : UInt32 × Table :=
  (maxSize, if maxSize < t.capacity then (setCapacity maxSize t).1 else t)

end Model

/-- The octets `emittedSize` counts for a field line list. -/
def listBytes (hs : List Header) : Nat := (hs.map fun h => h.name.length + h.value.length).sum

/-- The header a representation emits, if any. -/
def Spec.Out.header : Spec.Out → Option Header
  | .field h => some h
  | .update => none

/-- Spec and Proxygen decoder states agree. Proxygen shrinks its table when a reduction is
acknowledged (`Model.ackTableSize`); the spec waits for the size update that must follow. -/
structure Rel (c : Spec.Ctx) (t : Model.Table) (maxTable : UInt32) : Prop where
  inv : Inv t
  limit : maxTable.toNat = c.limit
  small : c.limit < 2 ^ 31
  table : match c.pending with
    | some m => t.entries = Spec.evictTo m c.dyn ∧ t.capacity.toNat = m ∧ m ≤ c.limit ∧ m < c.cap
    | none => t.entries = c.dyn ∧ t.capacity.toNat = c.cap

private theorem lookup_bound (dyn : List Header) (i : Nat) (h : Header)
    (hl : Spec.lookup dyn i = some h) : 1 ≤ i ∧ i ≤ 61 + dyn.length := by
  unfold Spec.lookup at hl
  rw [staticTable_length] at hl
  split at hl; · cases hl
  split at hl
  · exact ⟨by omega, by omega⟩
  · have := (List.getElem?_eq_some_iff.mp hl).1; exact ⟨by omega, by omega⟩

private theorem length_lt (t : Model.Table) (ht : Inv t) : t.entries.length < 2 ^ 26 := by
  have := length_le_tableSize t.entries; have := ht.fits; have := ht.cap; omega

private theorem index32 (i : Nat) (hi : i < 2 ^ 32) : (UInt64.ofNat i).toUInt32.toNat = i := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hi]

private theorem bitsOf (b : UInt8) :
    ((b &&& 128 ≠ 0) ↔ 128 ≤ b.toNat) ∧
    ((b &&& 64 = 0 ∧ b &&& 32 ≠ 0) ↔ (b.toNat % 128 < 64 ∧ 32 ≤ b.toNat % 128)) ∧
    (decide (b &&& 64 ≠ 0) = true ↔ 64 ≤ b.toNat % 128) := by
  have key : ∀ n, n < 256 → ((n &&& 128 ≠ 0) ↔ 128 ≤ n) ∧
      ((n &&& 64 = 0 ∧ n &&& 32 ≠ 0) ↔ (n % 128 < 64 ∧ 32 ≤ n % 128)) ∧
      (decide (n &&& 64 ≠ 0) = true ↔ 64 ≤ n % 128) := by decide +kernel
  have h := key b.toNat b.toNat_lt
  simp only [ne_eq, decide_eq_true_eq, ← UInt8.toNat_inj, UInt8.toNat_and] at h ⊢
  exact h

private theorem ofNat64 (i : Nat) (hi : i < 2 ^ 64) : (UInt64.ofNat i).toNat = i := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi]

theorem string_complete (huff : List UInt8 → Option (List UInt8)) (huffP : List UInt8 → List UInt8)
    (hhuff : ∀ d s, huff d = some s → huffP d = s) (maxLit : UInt32) (bs s rest : List UInt8)
    (h : Spec.decodeString proxygenIntLimit huff bs = some (s, rest))
    (hlit : bs.length ≤ maxLit.toNat) : Model.decodeLiteral maxLit huffP bs = .ok (s, rest) := by
  unfold Spec.decodeString at h
  cases hd : Spec.decodeIntLimited proxygenIntLimit 7 bs with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨len, r⟩ := p
    rw [hd] at h; dsimp only at h
    have hlen := decodeIntLimited_length _ _ _ _ _ hd
    have hv := decodeIntLimited_le _ _ _ _ _ hd
    simp only [proxygenIntLimit] at hv
    unfold Model.decodeLiteral
    rw [decodeInteger_complete 7 (by decide) bs len r hd]; dsimp only
    split at h
    · rename_i hle
      rw [ite_eq_right (by simp only [GT.gt, UInt64.lt_iff_toNat_lt, ofNat64 len (by omega),
          UInt32.toNat_toUInt64]; omega),
        ite_eq_right (by rw [ofNat64 len (by omega)]; omega), ofNat64 len (by omega)]
      split at h
      · rename_i hH
        cases hh : huff (r.take len) with
        | none => rw [hh] at h; cases h
        | some s' =>
          rw [hh] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_left ((and128 _).mpr hH), hhuff _ _ hh]
      · rename_i hH
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (fun hc => hH ((and128 _).mp hc))]
    · cases h

private theorem name_complete (huff : List UInt8 → Option (List UInt8))
    (huffP : List UInt8 → List UInt8) (hhuff : ∀ d s, huff d = some s → huffP d = s)
    (t : Model.Table) (ht : Inv t) (n : Nat) (hn : n = 6 ∨ n = 4) (mask : UInt8)
    (hmask : mask.toNat = 2 ^ n - 1) (maxLit : UInt32) (bs : List UInt8) (hd : Header)
    (rest : List UInt8) (hlit : bs.length ≤ maxLit.toNat) (hlow : Model.lowerAscii hd.name = hd.name)
    (h : Spec.decodeLiteral proxygenIntLimit huff t.entries n bs = some (hd, rest)) :
    ∃ r1, (if bs.headD 0 &&& mask ≠ 0 then
        (match Model.decodeInteger n bs with
        | .error e => .error e
        | .ok (index, rest) =>
          if Model.decoderIsValid t index.toUInt32 = false then .error .invalidIndex
          else match Model.getHeader t index.toUInt32 with
            | some e => .ok (e.name, rest)
            | none => .error .invalidIndex : Except DecodeError (List UInt8 × List UInt8))
      else match Model.decodeLiteral maxLit huffP bs.tail with
        | .error e => .error e
        | .ok (n, rest) => .ok (Model.lowerAscii n, rest)) = .ok (hd.name, r1) ∧
      Model.decodeLiteral maxLit huffP r1 = .ok (hd.value, rest) := by
  have hn' : 1 ≤ n ∧ n ≤ 8 := ⟨by omega, by omega⟩
  unfold Spec.decodeLiteral at h
  cases hi : Spec.decodeIntLimited proxygenIntLimit n bs with
  | none => rw [hi] at h; cases h
  | some p =>
    obtain ⟨i, r⟩ := p
    rw [hi] at h; dsimp only at h
    have hlen := decodeIntLimited_length _ _ _ _ _ hi
    have hm := decodeInteger_complete n hn' bs i r hi
    obtain ⟨b, tl, rfl⟩ : ∃ b tl, bs = b :: tl := by
      cases bs with
      | nil => simp at hlen
      | cons b tl => exact ⟨b, tl, rfl⟩
    obtain ⟨hz, hr⟩ := decodeIntLimited_prefix _ n hn'.1 b tl i r hi
    have hb : (b &&& mask).toNat = b.toNat % 2 ^ n := by
      rw [UInt8.toNat_and, hmask]; exact Nat.and_two_pow_sub_one_eq_mod _ _
    have hzero : ((b :: tl).headD 0 &&& mask ≠ 0) ↔ i ≠ 0 := by
      simp only [List.headD_cons, ne_eq, ← UInt8.toNat_inj, hb, UInt8.toNat_zero]
      exact ⟨fun h1 h2 => h1 (hz.mpr h2), fun h1 h2 => h1 (hz.mp h2)⟩
    split at h
    · rename_i h0
      rw [ite_eq_right (fun hc => (hzero.mp hc) h0)]
      cases hs : Spec.decodeString proxygenIntLimit huff r with
      | none => rw [hs] at h; cases h
      | some q =>
        obtain ⟨name, r'⟩ := q
        rw [hs] at h; dsimp only at h
        cases hv : Spec.decodeString proxygenIntLimit huff r' with
        | none => rw [hv] at h; cases h
        | some q' =>
          obtain ⟨value, r''⟩ := q'
          rw [hv] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hr := hr h0
          subst hr
          have h1 := Spec.decodeString_length _ _ _ _ _ hs
          refine ⟨r', ?_, string_complete huff huffP hhuff maxLit _ _ _ hv (by omega)⟩
          have hsc := string_complete huff huffP hhuff maxLit _ _ _ hs
            (by have := hlit; simp only [List.length_cons] at this; omega)
          rw [List.tail_cons, hsc]; dsimp only at hlow ⊢; rw [hlow]
    · rename_i h0
      rw [ite_eq_left (hzero.mpr h0), hm]; dsimp only
      cases hl : Spec.lookup t.entries i with
      | none => rw [hl] at h; cases h
      | some e =>
        rw [hl] at h; dsimp only at h
        cases hv : Spec.decodeString proxygenIntLimit huff r with
        | none => rw [hv] at h; cases h
        | some q =>
          obtain ⟨value, r'⟩ := q
          rw [hv] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb := lookup_bound _ _ _ hl
          have := length_lt t ht
          have hvalid : Model.decoderIsValid t (UInt64.ofNat i).toUInt32 = true := by
            rw [decoderIsValid_iff t ht, index32 i (by omega), hl]; rfl
          rw [ite_eq_right (by rw [hvalid]; decide), getHeader_eq t _ hvalid, index32 i (by omega), hl]
          exact ⟨r, rfl, string_complete huff huffP hhuff maxLit _ _ _ hv (by omega)⟩

/-- One representation: whenever the spec decodes it, Proxygen decodes it to the same header
and an agreeing state. -/
theorem step_complete (huff : List UInt8 → Option (List UInt8)) (huffP : List UInt8 → List UInt8)
    (hhuff : ∀ d s, huff d = some s → huffP d = s) (c : Spec.Ctx) (t : Model.Table)
    (maxTable : UInt32) (hR : Rel c t maxTable) (maxLit : UInt32) (start : Bool)
    (bs : List UInt8) (o : Spec.Out) (c' : Spec.Ctx) (rest : List UInt8)
    (h : Spec.step proxygenIntLimit huff c start bs = some (o, c', rest))
    (hlit : bs.length ≤ maxLit.toNat) (hsize : ∀ hd, o = .field hd → hd.size < 2 ^ 32)
    (hlow : ∀ hd, o = .field hd → Model.lowerAscii hd.name = hd.name) :
    ∃ t', Model.decodeHeader maxTable maxLit huffP t bs = .ok (o.header, t', rest) ∧
      Rel c' t' maxTable := by
  obtain ⟨b, tl, rfl⟩ : ∃ b tl, bs = b :: tl := by
    cases bs with
    | nil => simp [Spec.step] at h
    | cons b tl => exact ⟨b, tl, rfl⟩
  obtain ⟨b1, b2, b3⟩ := bitsOf b
  have hb := b.toNat_lt
  have hsmall := hR.small
  have hlim := hR.limit
  simp only [Spec.step] at h
  simp only [Model.decodeHeader]
  by_cases hu : 32 ≤ b.toNat ∧ b.toNat < 64
  · rw [ite_eq_left hu] at h
    rw [ite_eq_right (fun hc => by have := b1.mp hc; omega), ite_eq_left (b2.mpr ⟨by omega, by omega⟩)]
    cases start
    · simp at h
    cases hn : Spec.decodeIntLimited proxygenIntLimit 5 (b :: tl) with
    | none => rw [hn] at h; simp at h
    | some p =>
      obtain ⟨n, r⟩ := p
      rw [hn] at h; simp only [ite_true] at h
      by_cases hle : n ≤ c.limit ∧ n ≤ c.pending.getD n
      · rw [ite_eq_left hle] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hn32 : (UInt64.ofNat n).toUInt32.toNat = n := index32 n (by omega)
        unfold Model.sizeUpdate
        rw [decodeInteger_complete 5 (by decide) _ n r hn]; dsimp only
        rw [ite_eq_right (by simp only [GT.gt, UInt64.lt_iff_toNat_lt, ofNat64 n (by omega),
          UInt32.toNat_toUInt64]; omega)]
        obtain ⟨-, s2, s3, s4⟩ := setCapacity_spec _ t hR.inv (by rw [hn32]; omega)
        refine ⟨_, rfl, ⟨s4, hlim, hsmall, ?_⟩⟩
        dsimp only
        rw [s2, hn32, s3, hn32]
        have ht := hR.table
        have hle2 := hle.2
        split at ht
        · rename_i m hp
          simp only [hp, Option.getD_some] at hle2
          rw [ht.1, evictTo_evictTo _ _ hle2]; exact ⟨rfl, rfl⟩
        · rw [ht.1]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hle] at h; cases h
  · rw [ite_eq_right hu] at h
    replace hu : ¬ 32 ≤ b.toNat ∨ ¬ b.toNat < 64 := Decidable.not_and_iff_not_or_not.mp hu
    by_cases hm : c.pending.isSome = true
    · rw [ite_eq_left hm] at h; cases h
    rw [ite_eq_right hm] at h
    have hpn : c.pending = none := by
      cases hp : c.pending
      · rfl
      · rw [hp] at hm; exact absurd rfl hm
    have ht := hR.table
    rw [hpn] at ht
    obtain ⟨he, hc⟩ := ht
    have hlen := length_lt t hR.inv
    by_cases hi : 128 ≤ b.toNat
    · rw [ite_eq_left hi] at h
      rw [ite_eq_left (b1.mpr hi)]
      cases hd : Spec.decodeIntLimited proxygenIntLimit 7 (b :: tl) with
      | none => rw [hd] at h; simp at h
      | some p =>
        obtain ⟨i, r⟩ := p
        rw [hd] at h; dsimp only at h
        cases hl : Spec.lookup c.dyn i with
        | none => rw [hl] at h; simp at h
        | some e =>
          rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [← he] at hl
          have hbd := lookup_bound _ _ _ hl
          have hvalid : Model.decoderIsValid t (UInt64.ofNat i).toUInt32 = true := by
            rw [decoderIsValid_iff t hR.inv, index32 i (by omega), hl]; rfl
          unfold Model.decodeIndexed
          rw [decodeInteger_complete 7 (by decide) _ i r hd]; dsimp only
          have hne : ¬ (UInt64.ofNat i = 0 ∨ Model.decoderIsValid t (UInt64.ofNat i).toUInt32 = false) := by
            rintro (hc | hc)
            · have := congrArg UInt64.toNat hc; rw [ofNat64 i (by omega)] at this; simp at this; omega
            · rw [hvalid] at hc; cases hc
          rw [ite_eq_right hne, getHeader_eq t _ hvalid, index32 i (by omega), hl]
          exact ⟨t, rfl, hR⟩
    · rw [ite_eq_right hi] at h
      rw [ite_eq_right (fun hc => hi (b1.mp hc)), ite_eq_right (fun hc => by have := b2.mp hc; omega)]
      by_cases hx : 64 ≤ b.toNat
      · rw [ite_eq_left hx] at h
        cases hd : Spec.decodeLiteral proxygenIntLimit huff c.dyn 6 (b :: tl) with
        | none => rw [hd] at h; simp at h
        | some p =>
          obtain ⟨hdr, r⟩ := p
          rw [hd] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [← he] at hd
          obtain ⟨r1, hn1, hv1⟩ := name_complete huff huffP hhuff t hR.inv 6 (by decide) 0x3F rfl
            maxLit _ _ _ hlit (hlow _ rfl) hd
          have hidx : decide ((b :: tl).headD 0 &&& 64 ≠ 0) = true := b3.mpr (by omega)
          unfold Model.decodeLiteralHeader
          simp only [hidx, ite_true]
          rw [hn1]; dsimp only; rw [hv1]; dsimp only
          obtain ⟨a1, a2, -, a4⟩ := add_spec hdr t hR.inv (hsize _ rfl)
          refine ⟨_, rfl, ⟨a2, hlim, hsmall, ?_⟩⟩
          have e1 : (if true = true then (Model.add ⟨hdr.name, hdr.value⟩ t).1 else t) =
              (Model.add hdr t).1 := rfl
          show match c.pending with
            | some m => _ = Spec.evictTo m (Spec.insert c.cap hdr c.dyn) ∧ _ | none => _
          rw [hpn]; dsimp only
          rw [e1, a1, a4, he, hc]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right hx] at h
        cases hd : Spec.decodeLiteral proxygenIntLimit huff c.dyn 4 (b :: tl) with
        | none => rw [hd] at h; simp at h
        | some p =>
          obtain ⟨hdr, r⟩ := p
          rw [hd] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [← he] at hd
          obtain ⟨r1, hn1, hv1⟩ := name_complete huff huffP hhuff t hR.inv 4 (by decide) 0x0F rfl
            maxLit _ _ _ hlit (hlow _ rfl) hd
          have hidx : decide ((b :: tl).headD 0 &&& 64 ≠ 0) = false := by
            cases hq : decide ((b :: tl).headD 0 &&& 64 ≠ 0)
            · rfl
            · have := b3.mp (by simpa using hq); omega
          unfold Model.decodeLiteralHeader
          simp only [hidx, Bool.false_eq_true, ite_false]
          rw [hn1]; dsimp only; rw [hv1]; dsimp only
          exact ⟨t, rfl, hR⟩

private theorem realBytes_toNat (h : Header) (hs : h.name.length + h.value.length < 2 ^ 32) :
    (Model.realBytes h).toNat = h.name.length + h.value.length := by
  simp only [Model.realBytes, UInt32.toNat_ofNat']
  rw [Nat.min_eq_left (by omega)]; exact Nat.mod_eq_of_lt hs

private theorem stream_complete (huff : List UInt8 → Option (List UInt8))
    (huffP : List UInt8 → List UInt8) (hhuff : ∀ d s, huff d = some s → huffP d = s)
    (maxTable : UInt32) (maxUncomp : UInt64) (hmax : maxUncomp.toNat < 2 ^ 31) :
    ∀ (bs : List UInt8) (c : Spec.Ctx) (t : Model.Table) (start : Bool) (emitted : UInt32)
      (acc hs : List Header) (c' : Spec.Ctx), Rel c t maxTable →
      Spec.decodeBlock proxygenIntLimit huff c start bs = some (hs, c') →
      emitted.toNat + listBytes hs + 2 * bs.length ≤ maxUncomp.toNat →
      (∀ h ∈ hs, Model.lowerAscii h.name = h.name) →
      ∃ t', Model.streamLoop maxTable maxUncomp huffP t emitted acc bs = .ok (acc.reverse ++ hs, t') ∧
        Rel c' t' maxTable
  | [], c, t, start, emitted, acc, hs, c', hR, hdec, _, _ => by
    rw [Spec.decodeBlock] at hdec
    split at hdec; · cases hdec
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec; obtain ⟨rfl, rfl⟩ := hdec
    exact ⟨t, by rw [Model.streamLoop]; simp, hR⟩
  | b :: bs', c, t, start, emitted, acc, hs, c', hR, hdec, hbud, hlowAll => by
    have hlit : (b :: bs').length ≤ maxUncomp.toUInt32.toNat := by
      rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]; omega
    have hmax32 : maxUncomp.toNat < 2 ^ 32 := by omega
    rw [Spec.decodeBlock] at hdec
    split at hdec
    · rename_i hd c1 rest hstep
      have hrest := Spec.step_length _ _ _ _ _ _ _ _ hstep
      cases hrec : Spec.decodeBlock proxygenIntLimit huff c1 false rest with
      | none => rw [hrec] at hdec; cases hdec
      | some q =>
        obtain ⟨hs', c''⟩ := q
        rw [hrec] at hdec; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
        obtain ⟨rfl, rfl⟩ := hdec
        simp only [listBytes, List.map_cons, List.sum_cons, List.length_cons] at hbud
        have hsz : hd.size < 2 ^ 32 := by simp only [Header.size]; omega
        obtain ⟨t1, hm1, hR1⟩ := step_complete huff huffP hhuff c t maxTable hR _ start _ _ _ _ hstep
          hlit (fun _ he => by cases he; exact hsz)
          (fun _ he => by cases he; exact hlowAll hd (List.mem_cons_self ..))
        have hrb := realBytes_toNat hd (by omega)
        have he1 : (emitted + Model.realBytes hd).toNat = emitted.toNat + hd.name.length + hd.value.length := by
          rw [UInt32.toNat_add, hrb, Nat.mod_eq_of_lt (by omega)]; omega
        have he2 : (emitted + Model.realBytes hd + 2).toNat = emitted.toNat + hd.name.length + hd.value.length + 2 := by
          rw [UInt32.toNat_add, he1, Nat.mod_eq_of_lt (by simp; omega)]; simp
        obtain ⟨t2, hm2, hR2⟩ := stream_complete huff huffP hhuff maxTable maxUncomp hmax rest c1 t1 false
          (emitted + Model.realBytes hd + 2) (hd :: acc) hs' c'' hR1 hrec (by
            rw [he2]; simp only [listBytes] at hbud ⊢; simp at hrest; omega)
          (fun h hh => hlowAll h (List.mem_cons_of_mem _ hh))
        refine ⟨t2, ?_, hR2⟩
        rw [Model.streamLoop]
        split
        · rename_i heq; rw [hm1] at heq; cases heq
        · rename_i out t' rest' heq
          rw [hm1] at heq; simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          split
          · rename_i hgt
            simp only [Spec.Out.header, Option.map_some, Option.getD_some, GT.gt,
              UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, he1] at hgt
            omega
          · simp only [Spec.Out.header, Option.map_some, Option.getD_some]
            rw [hm2]; simp
    · rename_i c1 rest hstep
      have hrest := Spec.step_length _ _ _ _ _ _ _ _ hstep
      obtain ⟨t1, hm1, hR1⟩ := step_complete huff huffP hhuff c t maxTable hR _ start _ _ _ _ hstep
        hlit (fun _ he => by cases he) (fun _ he => by cases he)
      have he2 : (emitted + 0 + 2).toNat = emitted.toNat + 2 := by
        rw [UInt32.toNat_add]; simp; omega
      obtain ⟨t2, hm2, hR2⟩ := stream_complete huff huffP hhuff maxTable maxUncomp hmax rest c1 t1 true
        (emitted + 0 + 2) acc hs c' hR1 hdec (by
          rw [he2]; simp only [List.length_cons] at hrest hbud; omega) hlowAll
      refine ⟨t2, ?_, hR2⟩
      rw [Model.streamLoop]
      split
      · rename_i heq; rw [hm1] at heq; cases heq
      · rename_i out t' rest' heq
        rw [hm1] at heq; simp only [Except.ok.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        split
        · rename_i hgt
          simp only [Spec.Out.header, Option.map_none, Option.getD_none, GT.gt,
            UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64] at hgt
          simp at hgt; omega
        · simpa only [Spec.Out.header, Option.map_none, Option.getD_none] using hm2
    · cases hdec
termination_by bs => bs.length
decreasing_by all_goals (simp only [List.length_cons] at hrest ⊢; omega)

/-- Header block completeness: every block the spec decodes (with Proxygen's integer limits),
Proxygen decodes to the same field lines and an agreeing decoder state, provided the decoded
octets plus two per input octet fit `maxUncompressed_` (a sufficient bound for the
`emittedSize` check), every field name is lowercase (Proxygen lowercases literal names; RFC
9113 §8.2.1 requires lowercase names), and Proxygen's Huffman decoder agrees with §5.2 on valid
input. -/
theorem decodeStreaming_complete (huff : List UInt8 → Option (List UInt8))
    (huffP : List UInt8 → List UInt8) (hhuff : ∀ d s, huff d = some s → huffP d = s)
    (c : Spec.Ctx) (t : Model.Table) (maxTable : UInt32) (hR : Rel c t maxTable)
    (maxUncomp : UInt64) (hmax : maxUncomp.toNat < 2 ^ 31) (bs : List UInt8) (hs : List Header)
    (c' : Spec.Ctx) (hdec : Spec.decodeBlock proxygenIntLimit huff c true bs = some (hs, c'))
    (hbud : listBytes hs + 2 * bs.length ≤ maxUncomp.toNat)
    (hlow : ∀ h ∈ hs, Model.lowerAscii h.name = h.name) :
    ∃ t', Model.decodeStreaming maxTable maxUncomp huffP t bs = .ok (hs, t') ∧ Rel c' t' maxTable := by
  obtain ⟨t', h1, h2⟩ := stream_complete huff huffP hhuff maxTable maxUncomp hmax bs c t true 0 []
    hs c' hR hdec (by simp; omega) hlow
  exact ⟨t', by simpa [Model.decodeStreaming] using h1, h2⟩

/-- Every acknowledged SETTINGS_HEADER_TABLE_SIZE change keeps the states agreeing, however many
occur between blocks: Proxygen's table already has the smallest acknowledged maximum. -/
theorem ack_rel (c : Spec.Ctx) (t : Model.Table) (maxTable : UInt32) (hR : Rel c t maxTable)
    (n : UInt32) (hn : n.toNat < 2 ^ 31) :
    Rel (Spec.ack n.toNat c) (Model.ackTableSize n t).2 (Model.ackTableSize n t).1 := by
  have ht := hR.table
  unfold Model.ackTableSize
  have hdyn : (Spec.ack n.toNat c).dyn = c.dyn := rfl
  have hcap : (Spec.ack n.toNat c).cap = c.cap := rfl
  have hlim : (Spec.ack n.toNat c).limit = n.toNat := rfl
  cases hp : c.pending with
  | none =>
    rw [hp] at ht; obtain ⟨he, hc⟩ := ht
    by_cases hlt : n < t.capacity
    · rw [ite_eq_left hlt]
      have hlt' : n.toNat < c.cap := by rw [← hc]; exact UInt32.lt_iff_toNat_lt.mp hlt
      have hpe : (Spec.ack n.toNat c).pending = some n.toNat := by
        simp only [Spec.ack, ite_eq_left hlt', hp, Option.getD_none, Nat.min_self]
      obtain ⟨-, s2, s3, s4⟩ := setCapacity_spec n t hR.inv hn
      refine ⟨s4, rfl, hn, ?_⟩
      rw [hpe]; dsimp only
      rw [s2, s3, he, hdyn, hlim, hcap]; exact ⟨rfl, rfl, Nat.le_refl _, hlt'⟩
    · rw [ite_eq_right hlt]
      have hge : ¬ n.toNat < c.cap := by rw [← hc]; exact fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h)
      have hpe : (Spec.ack n.toNat c).pending = none := by simp only [Spec.ack, ite_eq_right hge, hp]
      refine ⟨hR.inv, rfl, hn, ?_⟩
      rw [hpe]; dsimp only
      rw [hdyn, hcap]; exact ⟨he, hc⟩
  | some m =>
    rw [hp] at ht; obtain ⟨he, hc, hml, hmc⟩ := ht
    by_cases hlt : n < t.capacity
    · rw [ite_eq_left hlt]
      have hnm : n.toNat < m := by rw [← hc]; exact UInt32.lt_iff_toNat_lt.mp hlt
      have hlt' : n.toNat < c.cap := by omega
      have hpe : (Spec.ack n.toNat c).pending = some n.toNat := by
        simp only [Spec.ack, ite_eq_left hlt', hp, Option.getD_some]
        rw [Nat.min_eq_left (by omega)]
      obtain ⟨-, s2, s3, s4⟩ := setCapacity_spec n t hR.inv hn
      refine ⟨s4, rfl, hn, ?_⟩
      rw [hpe]; dsimp only
      rw [s2, s3, he, hdyn, hlim, hcap, evictTo_evictTo _ _ (by omega)]
      exact ⟨rfl, rfl, Nat.le_refl _, hlt'⟩
    · rw [ite_eq_right hlt]
      have hmn : m ≤ n.toNat := by
        rw [← hc]; exact Nat.not_lt.mp (fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h))
      have hpe : (Spec.ack n.toNat c).pending = some m := by
        by_cases hlt' : n.toNat < c.cap
        · simp only [Spec.ack, ite_eq_left hlt', hp, Option.getD_some]; rw [Nat.min_eq_right hmn]
        · simp only [Spec.ack, ite_eq_right hlt', hp]
      refine ⟨hR.inv, rfl, hn, ?_⟩
      rw [hpe]; dsimp only
      rw [hdyn, hlim, hcap]; exact ⟨he, hc, hmn, hmc⟩

end ProxygenH2
