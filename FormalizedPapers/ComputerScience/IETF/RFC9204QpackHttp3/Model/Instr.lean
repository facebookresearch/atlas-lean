/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/QPACKDecoder.cpp`, `proxygen/lib/http/codec/compress/QPACKEncoder.cpp`, `proxygen/lib/http/codec/compress/HPACKConstants.h`, `proxygen/lib/http/codec/compress/QPACKStaticHeaderTable.cpp` and `proxygen/lib/http/codec/compress/QPACKHeaderTable.h` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Instr
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Table
import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Block

/-!
# Proxygen's QPACK instruction handling

Dispatch in `QPACKDecoder::decodeEncoderStreamInstruction` (QPACKDecoder.cpp:250-288),
`decodeHeaderQ` (:174-201) and `QPACKEncoder::decodeDecoderStream` (QPACKEncoder.cpp:364-399),
with the instruction codes of HPACKConstants.h:28-56; the static table of
QPACKStaticHeaderTable.cpp; the table effect of each encoder instruction once its integers and
strings are decoded; `QPACKEncoder::onInsertCountIncrement` and `onHeaderAck`
(QPACKEncoder.cpp:421-475) with `QPACKHeaderTable::onInsertCountIncrement` and
`setAcknowledgedInsertCount` (QPACKHeaderTable.h:126-146); and the blocked-section check of
`QPACKDecoder::decodeStreaming` (QPACKDecoder.cpp:33-52).
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

/-- `decodeEncoderStreamInstruction`: `Q_INSERT_NAME_REF` 0x80/6, `Q_INSERT_NO_NAME_REF` 0x40/5,
`Q_TABLE_SIZE_UPDATE` 0x20/5, else `Q_DUPLICATE`/5, outside a partially parsed value. -/
def encKind (b : UInt8) : EncKind × Nat :=
  if b &&& 0x80 ≠ 0 then (.insertNameRef, 6)
  else if b &&& 0x40 ≠ 0 then (.insertLiteral, 5)
  else if b &&& 0x20 ≠ 0 then (.setCapacity, 5)
  else (.duplicate, 5)

/-- `decodeDecoderStream`: `Q_HEADER_ACK` 0x80/7, `Q_CANCEL_STREAM` 0x40/6, else
`Q_INSERT_COUNT_INC`/6. -/
def decKind (b : UInt8) : DecKind × Nat :=
  if b &&& 0x80 ≠ 0 then (.sectionAck, 7)
  else if b &&& 0x40 ≠ 0 then (.streamCancel, 6)
  else (.insertCountInc, 6)

/-- `decodeHeaderQ`: `Q_INDEXED` 0x80/6, `Q_LITERAL_NAME_REF` 0x40/4, `Q_LITERAL` 0x20/3,
`Q_INDEXED_POST` 0x10/4, else `Q_LITERAL_NAME_REF_POST`/3. -/
def lineKind (b : UInt8) : LineKind × Nat :=
  if b &&& 0x80 ≠ 0 then (.indexed, 6)
  else if b &&& 0x40 ≠ 0 then (.literalNameRef, 4)
  else if b &&& 0x20 ≠ 0 then (.literalLiteral, 3)
  else if b &&& 0x10 ≠ 0 then (.indexedPost, 4)
  else (.literalPostNameRef, 3)

/-- The static-name and Huffman flags: `dbuf.peek() & (1 << prefixLength)`. -/
def flag (b : UInt8) (prefixLength : Nat) : Bool := b &&& UInt8.ofNat (2 ^ prefixLength) ≠ 0

/-- A decoded encoder instruction, with `uint64_t` integers as `decodeInteger` returns them. -/
inductive EncInstr where
  | setCapacity (c : UInt64)
  | insertStatic (wire : UInt64) (value : List UInt8)
  | insertDynamic (wire : UInt64) (value : List UInt8)
  | insertLiteral (name value : List UInt8)
  | duplicate (wire : UInt64)

/- `HPACKHeaderName{name}` stores a new name lowercased: `folly::toLowerAscii`, or the lowercase
form of a common header (HPACKHeaderName.h:138-149). RFC9113Http2Hpack transcribes it as
`ProxygenH2.Model.lowerAscii`; HPACKHeaderName.h has the same git blob at both pins. -/
export ProxygenH2.Model (lowerAscii)

/-- `s_tableEntries` (QPACKStaticHeaderTable.cpp:22-123), in source order. -/
def staticEntries : List (String × String) :=
  [(":authority", ""),
   (":path", "/"),
   ("age", "0"),
   ("content-disposition", ""),
   ("content-length", "0"),
   ("cookie", ""),
   ("date", ""),
   ("etag", ""),
   ("if-modified-since", ""),
   ("if-none-match", ""),
   ("last-modified", ""),
   ("link", ""),
   ("location", ""),
   ("referer", ""),
   ("set-cookie", ""),
   (":method", "CONNECT"),
   (":method", "DELETE"),
   (":method", "GET"),
   (":method", "HEAD"),
   (":method", "OPTIONS"),
   (":method", "POST"),
   (":method", "PUT"),
   (":scheme", "http"),
   (":scheme", "https"),
   (":status", "103"),
   (":status", "200"),
   (":status", "304"),
   (":status", "404"),
   (":status", "503"),
   ("accept", "*/*"),
   ("accept", "application/dns-message"),
   ("accept-encoding", "gzip, deflate, br"),
   ("accept-ranges", "bytes"),
   ("access-control-allow-headers", "cache-control"),
   ("access-control-allow-headers", "content-type"),
   ("access-control-allow-origin", "*"),
   ("cache-control", "max-age=0"),
   ("cache-control", "max-age=2592000"),
   ("cache-control", "max-age=604800"),
   ("cache-control", "no-cache"),
   ("cache-control", "no-store"),
   ("cache-control", "public, max-age=31536000"),
   ("content-encoding", "br"),
   ("content-encoding", "gzip"),
   ("content-type", "application/dns-message"),
   ("content-type", "application/javascript"),
   ("content-type", "application/json"),
   ("content-type", "application/x-www-form-urlencoded"),
   ("content-type", "image/gif"),
   ("content-type", "image/jpeg"),
   ("content-type", "image/png"),
   ("content-type", "text/css"),
   ("content-type", "text/html; charset=utf-8"),
   ("content-type", "text/plain"),
   ("content-type", "text/plain;charset=utf-8"),
   ("range", "bytes=0-"),
   ("strict-transport-security", "max-age=31536000"),
   ("strict-transport-security", "max-age=31536000; includesubdomains"),
   ("strict-transport-security", "max-age=31536000; includesubdomains; preload"),
   ("vary", "accept-encoding"),
   ("vary", "origin"),
   ("x-content-type-options", "nosniff"),
   ("x-xss-protection", "1; mode=block"),
   (":status", "100"),
   (":status", "204"),
   (":status", "206"),
   (":status", "302"),
   (":status", "400"),
   (":status", "403"),
   (":status", "421"),
   (":status", "425"),
   (":status", "500"),
   ("accept-language", ""),
   ("access-control-allow-credentials", "FALSE"),
   ("access-control-allow-credentials", "TRUE"),
   ("access-control-allow-headers", "*"),
   ("access-control-allow-methods", "get"),
   ("access-control-allow-methods", "get, post, options"),
   ("access-control-allow-methods", "options"),
   ("access-control-expose-headers", "content-length"),
   ("access-control-request-headers", "content-type"),
   ("access-control-request-method", "get"),
   ("access-control-request-method", "post"),
   ("alt-svc", "clear"),
   ("authorization", ""),
   ("content-security-policy", "script-src 'none'; object-src 'none'; base-uri 'none'"),
   ("early-data", "1"),
   ("expect-ct", ""),
   ("forwarded", ""),
   ("if-range", ""),
   ("origin", ""),
   ("purpose", "prefetch"),
   ("server", ""),
   ("timing-allow-origin", "*"),
   ("upgrade-insecure-requests", "1"),
   ("user-agent", ""),
   ("x-forwarded-for", ""),
   ("x-frame-options", "deny"),
   ("x-frame-options", "sameorigin")]

/-- `QPACKStaticHeaderTable::get()` (QPACKStaticHeaderTable.cpp:146-150), as the
`StaticHeaderTable` constructor (StaticHeaderTable.cpp:106-121) builds it: each pair becomes an
`HPACKHeader` (HPACKHeader.h:44-46), whose `HPACKHeaderName` stores the name lowercased
(HPACKHeaderName.h:31-33, 138-149); `init` (HeaderTable.cpp:20-31) sets the capacity to the
entries' total `bytes()`; and the entries are added last first, so the newest, external index 1,
is `s_tableEntries[0]`. -/
def staticTable : Table :=
  let hs := staticEntries.map fun e =>
    (⟨lowerAscii e.1.toUTF8.toList, e.2.toUTF8.toList⟩ : Header)
  hs.reverse.foldl (fun t h => (add h t).1) ⟨[], 0, 0, (hs.map bytes32).foldl (· + ·) 0⟩

/-- A static reference after its index is decoded (QPACKDecoder.cpp:312-320):
`QPACKDecoder::isValid` (:395-400) on the decoded integer plus one, then `QPACKContext::getHeader`
(QPACKContext.cpp:19-25), which is `getStaticTable().getHeader(index)` (HeaderTable.cpp:106-109);
`none` is INVALID_INDEX. -/
def staticRef (wire : UInt64) : Option Header :=
  if wire + 1 > u32max ∨ isValid staticTable (wire + 1).toUInt32 = false then none
  else staticTable.entries[(wire + 1).toUInt32.toNat - 1]?

/-- One encoder instruction after decoding: `handleTableSizeUpdate` (HPACKDecoderBase.cpp:65-85,
whose `setCapacity` result is ignored), `decodeLiteralHeaderQ` with `indexing` (QPACKDecoder.cpp:
290-365: index check, early name-size check, the name as an `HPACKHeaderName`, then
`table_.add`) and the duplicate branch
(:272-287). A static name reference reads `staticRef`. -/
def encStep (maxTableSize : UInt32) (t : QTable) : EncInstr → Except QError QTable
  | .setCapacity c =>
    if c > maxTableSize.toUInt64 then .error .invalidTableSize
    else .ok ⟨(setCapacityQ c.toUInt32 t.tbl).1, t.insertCount⟩
  | .insertStatic w v =>
    match staticRef w with
    | none => .error .invalidIndex
    | some e => if (qadd ⟨e.name, v⟩ t).2 then .ok (qadd ⟨e.name, v⟩ t).1 else .error .insertTooLarge
  | .insertDynamic w v =>
    match encoderRef t w with
    | none => .error .invalidIndex
    | some e => if (qadd ⟨e.name, v⟩ t).2 then .ok (qadd ⟨e.name, v⟩ t).1 else .error .insertTooLarge
  | .insertLiteral n v =>
    if n.length + 32 > t.tbl.capacity.toNat then .error .insertTooLarge
    else if (qadd ⟨lowerAscii n, v⟩ t).2 then .ok (qadd ⟨lowerAscii n, v⟩ t).1
    else .error .insertTooLarge
  | .duplicate w =>
    match encoderRef t w with
    | none => .error .invalidIndex
    | some e => if (qadd e t).2 then .ok (qadd e t).1 else .error .insertTooLarge

/-- `onInsertCountIncrement(uint32_t inserts)` called with the decoded `uint64_t` (implicit
narrowing), then `QPACKHeaderTable::onInsertCountIncrement(uint32_t)`. -/
def insertCountInc (insertCount acked : UInt32) (inc : UInt64) : Except QError UInt32 :=
  let n : UInt32 := inc.toUInt32
  if n = 0 then .error .invalidAck
  else if n > insertCount ∨ acked > insertCount - n then .error .invalidAck
  else .ok (acked + n)

/-- `onHeaderAck(streamId, all = false)`: the stream's outstanding blocks are `outstanding`, as
the `maxInUseIndex` of each, oldest first; an absent stream is INVALID_ACK; otherwise the oldest
is removed and `setAcknowledgedInsertCount` keeps the larger count. -/
def sectionAck (outstanding : UInt64 → List UInt32) (acked : UInt32) (stream : UInt64) :
    Except QError ((UInt64 → List UInt32) × UInt32) :=
  match outstanding stream with
  | [] => .error .invalidAck
  | r :: rs => .ok (fun s => if s = stream then rs else outstanding s,
      if r < acked then acked else r)

/-- The blocked-section branch of `decodeStreaming`: a section is queued when its Required
Insert Count exceeds the insert count, unless `queue_.size() >= maxBlocking_`. -/
def admitSection (maxBlocking queued : Nat) (ric insertCount : UInt32) : Except QError Nat :=
  if ric > insertCount then
    (if queued ≥ maxBlocking then .error .tooManyBlocking else .ok (queued + 1))
  else .ok queued

end Model

end ProxygenH3
