/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/compress/QPACKDecoder.cpp` and `proxygen/lib/http/codec/compress/QPACKEncoder.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

/-!
# Proxygen's Required Insert Count and Base arithmetic

`Model` transcribes the arithmetic of `QPACKDecoder::decodePrefix` (QPACKDecoder.cpp:58-138) on
the decoded prefix integers, with its `uint64_t` locals and `uint32_t` results, and the prefix
that `QPACKEncoder::completeEncode` writes (QPACKEncoder.cpp:64-81). Prefix-integer decoding is
`HPACKDecodeBuffer::decodeInteger` (RFC 7541 §5.1), outside this package.
-/

set_option autoImplicit false

namespace ProxygenH3

/-- The values of `HPACK::DecodeError` (HPACKConstants.h:76-92) that the QPACK model raises. -/
inductive QError where
  | invalidIndex
  | invalidTableSize
  | invalidAck
  | tooManyBlocking
  | insertTooLarge
  deriving DecidableEq, Repr

namespace Model

/-- `std::numeric_limits<uint32_t>::max()` as a `uint64_t`. -/
def u32max : UInt64 := 0xFFFFFFFF

/-- `QPACKContext::getMaxEntries(tableSize)` (QPACKContext.h:67-69). -/
def maxEntries (tableSize : UInt32) : UInt32 := tableSize / 32

/-- The Required Insert Count half of `decodePrefix` (QPACKDecoder.cpp:58-102) after `wireRIC`
is decoded; `maxTableSize` is the SETTINGS_QPACK_MAX_TABLE_CAPACITY Proxygen advertised. -/
def decodeRic (maxTableSize insertCount : UInt32) (wireRic : UInt64) : Except QError UInt64 := do
  let maxEntries : UInt64 := (maxEntries maxTableSize).toUInt64
  let fullRange : UInt64 := 2 * maxEntries
  let ric ←
    if wireRic = 0 then pure 0
    else if maxEntries = 0 then throw .invalidIndex
    else if wireRic > fullRange then throw .invalidIndex
    else
      let maxValue : UInt64 := insertCount.toUInt64 + maxEntries
      let maxWrapped : UInt64 := maxValue / fullRange * fullRange
      let r : UInt64 := maxWrapped + wireRic - 1
      if r > maxValue then (if r < fullRange then throw .invalidIndex else pure (r - fullRange))
      else pure r
  if ric > u32max then throw .invalidIndex
  pure ric

/-- The Base half of `decodePrefix` (QPACKDecoder.cpp:109-135) after the sign bit and Delta Base
are decoded; `baseIndex_` is `uint32_t`. -/
def decodeBase (ric : UInt64) (neg : Bool) (delta : UInt64) : Except QError UInt32 :=
  if neg then (if delta ≥ ric then throw .invalidIndex else pure (ric - delta - 1).toUInt32)
  else if delta > u32max ∨ ric ≥ u32max - delta then throw .invalidIndex
  else pure (ric + delta).toUInt32

/-- The prefix `completeEncode` writes (QPACKEncoder.cpp:64-81): the encoded Required Insert
Count, the sign bit and Delta Base, in `uint32_t` arithmetic; `maxTableSize` is the peer's
SETTINGS_QPACK_MAX_TABLE_CAPACITY. For Required Insert Count 0 it writes 0 twice, whatever
`baseIndex` is (QPACKEncoder.cpp:64-67):

```cpp
  // encode the prefix
  if (requiredInsertCount == 0) {
    streamBuffer_.encodeInteger(0); // required insert count
    streamBuffer_.encodeInteger(0); // delta base
```

so Sign and Delta Base are 0 and the decoder reads Base 0. RFC 9204 §4.5.1.2 allows this: "A
field section that was encoded without references to the dynamic table can use any value for the
Base; setting Delta Base to zero is one of the most efficient encodings." The C++ divides by
`2 * MaxEntries` only for a nonzero Required Insert Count, which cannot arise when
`MaxEntries = 0` (no entry fits); Lean's `% 0` totalizes that case. -/
def encodePrefix (maxTableSize ric base : UInt32) : UInt64 × Bool × UInt64 :=
  if ric = 0 then (0, false, 0)
  else
    let wire : UInt32 := ric % (2 * maxEntries maxTableSize) + 1
    if ric > base then (wire.toUInt64, true, (ric - base - 1).toUInt64)
    else (wire.toUInt64, false, (base - ric).toUInt64)

end Model

end ProxygenH3
