/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Varint

/-!
# The Capsule Protocol (RFC 9297 §3.2-3.3)

A data stream that uses the Capsule Protocol is a sequence of capsules, each a type, a length
and that many octets of value. A receiver skips capsules of unknown type (§3.2); a stream that
ends cleanly inside a capsule, or a known capsule whose value does not hold exactly its fields,
is malformed (§3.3). `known t` says whether the receiver understands type `t`; `valid t v` whether
value `v` holds exactly the fields of a type-`t` capsule.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Spec

/-- The capsules of a complete, well-formed stream, as the (type, length) header of each, unknown
types included (their values are skipped, §3.2; a known type's value must hold its fields, §3.3);
`none` when the stream is malformed under §3.3. -/
def capsules (known : Nat → Bool) (valid : Nat → List UInt8 → Bool) (bs : List UInt8) :
    Option (List (Nat × Nat)) :=
  if _h : bs = [] then some []
  else
    match hv : varint bs with
    | none => none
    | some (t, n) =>
      match varint (bs.drop n) with
      | none => none
      | some (l, k) =>
        if (bs.drop (n + k)).length < l then none
        else if known t && !valid t ((bs.drop (n + k)).take l) then none
        else
          have : 1 ≤ n := (varint_length hv).1
          (capsules known valid ((bs.drop (n + k)).drop l)).map ((t, l) :: ·)
termination_by bs.length
decreasing_by
  have : bs.length ≠ 0 := fun h0 => _h (List.length_eq_zero_iff.mp h0)
  simp only [List.length_drop]; omega

end Spec

end ProxygenH3
