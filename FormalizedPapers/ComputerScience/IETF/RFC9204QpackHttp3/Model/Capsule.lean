/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/CapsuleCodec.cpp` and `proxygen/lib/http/codec/CapsuleCodec.h` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Capsule
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint

/-!
# Proxygen's capsule parser

`CapsuleCodec::onIngress(data, eom)` (CapsuleCodec.cpp:15-99) with its four parse states
(CapsuleCodec.h:67-72); `decodeQuicInteger(cursor)` takes its default `atMost` of 8. `known`
stands for the virtual `canParseCapsule` and `valid t v` for a `parseCapsule` that succeeds and
consumes exactly the declared length. Every other parser outcome is reported as PARSE_ERROR
here; Proxygen reports the parser's own error code when it returns one (:63-66) and PARSE_ERROR
on a length mismatch (:67-70). The ingress `IOBufQueue` is the list of retained octets; the
`onCapsule` and `onConnectionError` callbacks are recorded as events. `onCapsule` reports a capsule
header: it fires once the length is decoded and before `canParseCapsule` is consulted
(CapsuleCodec.cpp:44-49), so a capsule of unknown type is reported and then skipped.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

/-- `CapsuleCodec::ErrorCode` values the parser raises (CapsuleCodec.h:19-25). -/
inductive CError where
  | parseUnderflow | parseError
  deriving DecidableEq, Repr

/-- `ParseState` (CapsuleCodec.h:67-72). -/
inductive PS where
  | headerType | length | payload | skip
  deriving DecidableEq, Repr

/-- The callbacks: `capsule t l` is `onCapsule(t, l)`, which reports every capsule header, unknown
types included, before the value is parsed or skipped:

```cpp
        if (callback_) {
          callback_->onCapsule(curCapsuleType_, curCapsuleLength_);
        }
        if (!canParseCapsule(curCapsuleType_)) {
          parseState_ = ParseState::SKIP_CAPSULE;
          break;
```

(CapsuleCodec.cpp:44-49). It does not mean the value was parsed or delivered. `error e` is
`onConnectionError(e)`. -/
inductive CEvent where
  | capsule (type len : Nat)
  | error (e : CError)
  deriving DecidableEq, Repr

/-- Codec state across `onIngress` calls: `parseState_`, `curCapsuleType_`, `curCapsuleLength_`,
the retained ingress octets, and `connError_`. -/
structure CState where
  /-- `parseState_`. -/
  ps : PS
  /-- `curCapsuleType_`. -/
  type : Nat
  /-- `curCapsuleLength_`. -/
  len : Nat
  /-- The retained ingress octets. -/
  ingress : List UInt8
  /-- `connError_`. -/
  err : Option CError
  deriving DecidableEq, Repr

/-- The codec as constructed; `curCapsuleType_` starts at `UINT64_MAX` (CapsuleCodec.h:62). -/
def CState.init : CState := ⟨.headerType, 2 ^ 64 - 1, 0, [], none⟩

/-- Where the loop stopped: state, type, length, unconsumed octets, `connError_`,
`needMoreData`, and the events so far. -/
structure Stop where
  /-- The parse state. -/
  ps : PS
  /-- The current capsule type. -/
  type : Nat
  /-- The current capsule length. -/
  len : Nat
  /-- The unconsumed octets. -/
  rest : List UInt8
  /-- `connError_`. -/
  err : Option CError
  /-- `needMoreData`. -/
  needMore : Bool
  /-- The events so far. -/
  events : List CEvent

/-- One `while (!connError_ && remainingLength > 0)` iteration and the switch case it enters,
with the `[[fallthrough]]`s from CAPSULE_HEADER_TYPE to CAPSULE_LENGTH to CAPSULE_PAYLOAD.
`fuel` bounds the iterations; each consumes an octet except a zero-length skip. -/
def loop (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) :
    Nat → PS → Nat → Nat → List UInt8 → Stop
  | 0, ps, t, l, cur => ⟨ps, t, l, cur, none, false, []⟩
  | fuel + 1, ps, t, l, cur =>
    if cur = [] then ⟨ps, t, l, cur, none, false, []⟩
    else
      -- CAPSULE_LENGTH, entered by fallthrough or directly
      let lengthCase (t : Nat) (cur : List UInt8) : Stop :=
        match decodeQuicInteger cur 8 with
        | none => ⟨.length, t, l, cur, some .parseUnderflow, true, []⟩
        | some (len, n) =>
          let cur := cur.drop n
          let ev := CEvent.capsule t len.toNat
          if !known t then
            let r := loop known valid fuel .skip t len.toNat cur
            { r with events := ev :: r.events }
          else if cur.length < len.toNat then
            ⟨.payload, t, len.toNat, cur, some .parseUnderflow, true, [ev]⟩
          else if !valid t (cur.take len.toNat) then
            ⟨.payload, t, len.toNat, cur.drop len.toNat, some .parseError, false, [ev]⟩
          else
            let r := loop known valid fuel .headerType t len.toNat (cur.drop len.toNat)
            { r with events := ev :: r.events }
      match ps with
      | .headerType =>
        match decodeQuicInteger cur 8 with
        | none => ⟨.headerType, t, l, cur, some .parseUnderflow, true, []⟩
        | some (ty, n) => lengthCase ty.toNat (cur.drop n)
      | .length => lengthCase t cur
      | .payload =>
        if cur.length < l then ⟨.payload, t, l, cur, some .parseUnderflow, true, []⟩
        else if !valid t (cur.take l) then ⟨.payload, t, l, cur.drop l, some .parseError, false, []⟩
        else loop known valid fuel .headerType t l (cur.drop l)
      | .skip =>
        let k := min l cur.length
        loop known valid fuel (if l - k = 0 then .headerType else .skip) t (l - k) (cur.drop k)

/-- `CapsuleCodec::onIngress(data, eom)`. A buffer that ends inside a capsule is retained for
the next call unless `eom`; any other error is reported through `onConnectionError`, which
leaves `connError_` set; the queue is then emptied (`ingress_.move()`). -/
def onIngress (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) (st : CState)
    (data : List UInt8) (eom : Bool) : CState × List CEvent :=
  match st.err with
  | some e => ({ st with ingress := [] }, [.error e])
  | none =>
    let buf := st.ingress ++ data
    let r := loop known valid (2 * buf.length + 2) st.ps st.type st.len buf
    match r.err with
    | some e =>
      if r.needMore && !eom then (⟨r.ps, r.type, r.len, r.rest, none⟩, r.events)
      else (⟨r.ps, r.type, r.len, [], some e⟩, r.events ++ [.error e])
    | none => (⟨r.ps, r.type, r.len, [], none⟩, r.events)

/-- Feed a sequence of reads, `eom` on the last. -/
def feed (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) : CState → List (List UInt8) →
    CState × List CEvent
  | st, [] => (st, [])
  | st, [d] => onIngress known valid st d true
  | st, d :: ds =>
    let r := onIngress known valid st d false
    let r2 := feed known valid r.1 ds
    (r2.1, r.2 ++ r2.2)

end Model

end ProxygenH3
