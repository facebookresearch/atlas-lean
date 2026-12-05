/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Prelude

/-!
# RTP header extension elements (RFC 8285 §4.1.2, §4.2, §4.3)

The extension data that follows the 4-octet §5.3.1 header is a sequence of elements and
padding octets. `oneByte` parses the one-byte form (defined-by-profile value 0xBEDE),
`twoByte` the two-byte form (0x100 followed by 4 application bits).
-/

namespace Rtp.Spec

/-- One extension element: local identifier and data. -/
structure Element where
  /-- The local identifier: 1-14 in the one-byte form, 1-255 in the two-byte form. -/
  id : Nat
  /-- The element's data octets. -/
  data : List UInt8
  deriving DecidableEq, Repr

/-- §4.2 one-byte form. A zero octet is padding (§4.1.2). ID 15 (§4.2) and ID 0 with a
nonzero length field (§4.1.2) end processing; the elements before them count. An element
whose `len + 1` data octets run past the end makes the extension malformed (`none`; the
RFC does not say more). The `Bool` is whether a terminator ended processing. `fuel` is
only a recursion bound: `oneByte` passes the length, and every step consumes an octet.
`acc` holds the elements so far, last first: the recursion is a loop, and each step looks
only at the octets it consumes. -/
def oneByteAux : Nat → List UInt8 → List Element → Option (List Element × Bool)
  | 0, _, acc => some (acc.reverse, false)
  | _ + 1, [], acc => some (acc.reverse, false)
  | n + 1, h :: t, acc =>
    if h.toNat = 0 then oneByteAux n t acc
    else if h.toNat / 16 = 15 ∨ h.toNat / 16 = 0 then some (acc.reverse, true)
    else
      let d := t.take (h.toNat % 16 + 1)
      if d.length < h.toNat % 16 + 1 then none
      else oneByteAux n (t.drop (h.toNat % 16 + 1)) (⟨h.toNat / 16, d⟩ :: acc)

/-- §4.2 one-byte form of a whole extension. -/
def oneByte (bs : List UInt8) : Option (List Element × Bool) := oneByteAux bs.length bs []

/-- §4.3 two-byte form: an ID octet (1-255; a zero octet is padding) and a length octet
counting the data octets, zero allowed. `fuel` and `acc` as in `oneByteAux`. -/
def twoByteAux : Nat → List UInt8 → List Element → Option (List Element)
  | 0, _, acc => some acc.reverse
  | _ + 1, [], acc => some acc.reverse
  | n + 1, h :: t, acc =>
    if h.toNat = 0 then twoByteAux n t acc
    else match t with
      | [] => none
      | l :: t' =>
        let d := t'.take l.toNat
        if d.length < l.toNat then none
        else twoByteAux n (t'.drop l.toNat) (⟨h.toNat, d⟩ :: acc)

/-- §4.3 two-byte form of a whole extension. -/
def twoByte (bs : List UInt8) : Option (List Element) := twoByteAux bs.length bs []

/-- §4.2: the one-byte form's defined-by-profile value. -/
def oneByteProfile : Nat := 0xBEDE

/-- §4.3: the two-byte form's defined-by-profile values, 0x1000-0x100F. -/
def isTwoByteProfile (p : Nat) : Bool := p / 16 == 0x100

end Rtp.Spec
