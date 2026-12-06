/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/HeaderTable.cpp`, `proxygen/lib/http/codec/compress/HeaderTable.h` and `proxygen/lib/http/codec/compress/HPACKHeader.h` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

- `proxygen/lib/http/codec/compress/QPACKDecoder.cpp` (the `QPACKHeaderTable` override and decoder validity checks) from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Table
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Ric

/-!
# Proxygen's QPACK decoder table

`QPACKHeaderTable` derives from `HeaderTable`. `HeaderTable` is the transcription of the
RFC9113Http2Hpack development, exported here: `ProxygenH2.Model.Table`, `headerBytes`,
`bytes32`, `removeLast`, `evictLoop`, `evict`, `reset`, `add`, `setCapacity` and `isValid`, with
the ring buffer (`table_`, `head_`, `length()`, `toInternal`/`toExternal`) abstracted as the
newest-first list. That development transcribes HeaderTable.cpp, HeaderTable.h and HPACKHeader.h
at proxygen `d195bf2e25f7`, and the three files have the same git blobs at this package's pin
, so the transcription is the pinned code. This module adds the
decoder's `QPACKHeaderTable` override of `evict`, `insertCount_`, and the reference checks of
`QPACKDecoder::isValid` and `QPACKHeaderTable::isValid` with their `int64_t` and `uint32_t`
arithmetic; a decoder table has no names index and tracks no references.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

export ProxygenH2.Model (headerBytes bytes32 Table removeLast evictLoop evict reset add setCapacity
  isValid)

/-- `QPACKHeaderTable::canEvict` for a decoder, whose `trackReferences_` is false
(QPACKHeaderTable.cpp:174-177). -/
def canEvictD (t : Table) (needed : UInt32) : Bool := needed ≤ t.capacity

/-- `QPACKHeaderTable::evict` (QPACKHeaderTable.cpp:166-172) for a decoder. -/
def qevict (needed desired : UInt32) (t : Table) : Table × UInt32 :=
  if t.bytes + needed < desired ∨ canEvictD t (t.bytes + needed - desired) = false then (t, 0)
  else evict needed desired t

/-- `HeaderTable::add` (HeaderTable.cpp:33-65) with its virtual `evict` resolved to the QPACK
override. -/
def addQ (h : Header) (t : Table) : Table × Bool :=
  if bytes32 h > t.capacity then (reset t, false)
  else
    let r := if t.bytes + bytes32 h > t.capacity then qevict (bytes32 h) t.capacity t else (t, 1)
    if r.2 = 0 then (r.1, false)
    else ({ r.1 with entries := h :: r.1.entries, bytes := r.1.bytes + bytes32 h,
                     size := r.1.size + 1 }, true)

/-- `HeaderTable::setCapacity` (HeaderTable.cpp:151-172) with the QPACK `evict`. -/
def setCapacityQ (c : UInt32) (t : Table) : Table × Bool :=
  if c = t.capacity then (t, true)
  else if c < t.capacity then
    if (qevict 0 c t).1.bytes > c then ((qevict 0 c t).1, false)
    else ({ (qevict 0 c t).1 with capacity := c }, true)
  else ({ t with capacity := c }, true)

/-- A decoder's `QPACKHeaderTable`: the `HeaderTable` state and `insertCount_`. -/
structure QTable where
  /-- The `HeaderTable` state. -/
  tbl : Table
  /-- `insertCount_`. -/
  insertCount : UInt32
  deriving DecidableEq, Repr

/-- `QPACKHeaderTable::add` (QPACKHeaderTable.cpp:45-68) for a decoder: it refuses to wrap
`insertCount_`; `minFree_` is 0, so the draining loop never runs; `HeaderTable::add` counts the
insert (HeaderTable.cpp:63). -/
def qadd (h : Header) (t : QTable) : QTable × Bool :=
  if t.insertCount = 0xFFFFFFFF then (t, false)
  else (⟨(addQ h t.tbl).1, if (addQ h t.tbl).2 then t.insertCount + 1 else t.insertCount⟩,
    (addQ h t.tbl).2)

/-- The implicit `int64_t` to `uint32_t` conversion, modulo `2^32`. -/
def toU32 (x : Int) : UInt32 := UInt32.ofNat (x % 4294967296).toNat

/-- `QPACKHeaderTable::isValid(index, base)` (QPACKHeaderTable.cpp:196-205); base 0 means
"relative to the insert count". -/
def qIsValid (t : QTable) (index base : UInt32) : Bool :=
  isValid t.tbl (toU32 (if base > 0 then (index.toNat : Int) - ((base.toNat : Int) - t.insertCount.toNat)
    else index.toNat))

/-- `QPACKDecoder::isValid` (QPACKDecoder.cpp:395-412) for a dynamic reference; `index` is the
decoded integer plus one. -/
def decoderIsValid (t : QTable) (baseIndex : UInt32) (index : UInt64) (aboveBase : Bool) : Bool :=
  if index > u32max then false
  else if aboveBase then
    (if baseIndex.toUInt64 + index > u32max then false
     else qIsValid t 1 (baseIndex.toUInt64 + index).toUInt32)
  else qIsValid t index.toUInt32 baseIndex

/-- `QPACKContext::getHeader` (QPACKContext.cpp:19-33) for a dynamic reference, through
`QPACKHeaderTable::getHeader` and `toInternal` (QPACKHeaderTable.cpp:127-131, 248-255). -/
def getDynamic (t : QTable) (index base : UInt32) (aboveBase : Bool) : Option Header :=
  let i : UInt32 := if aboveBase then 1 else index
  let b : UInt32 := if aboveBase then base + index else base
  t.tbl.entries[(if b > 0 then t.insertCount - (b - i + 1) + 1 else i).toNat - 1]?

/-- A dynamic reference in a field line after its index is decoded (`decodeIndexedHeaderQ`,
QPACKDecoder.cpp:367-393; the name of `decodeLiteralHeaderQ`, :300-320); `none` is
INVALID_INDEX. -/
def fieldRef (t : QTable) (baseIndex : UInt32) (post : Bool) (wire : UInt64) : Option Header :=
  if decoderIsValid t baseIndex (wire + 1) post then getDynamic t (wire + 1).toUInt32 baseIndex post
  else none

/-- A dynamic reference in an encoder instruction: `decodeEncoderStream` sets `baseIndex_` to 0
(QPACKDecoder.cpp:217). -/
def encoderRef (t : QTable) (wire : UInt64) : Option Header := fieldRef t 0 false wire

end Model

end ProxygenH3
