/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Varint

/-!
# Binary HTTP framing indicator (RFC 9292 §3.3)

The first integer of a message says whether it is a request or a response and whether its
sections have known lengths. Integers need not use their shortest encoding (§3).
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Spec

/-- §3.3: the framing indicator; `(isRequest, knownLength)` for the four defined values. -/
def framing (bs : List UInt8) : Option (Option (Bool × Bool) × Nat) :=
  match varint bs with
  | none => none
  | some (v, n) =>
    some ((if v = 0 then some (true, true) else if v = 1 then some (false, true)
      else if v = 2 then some (true, false) else if v = 3 then some (false, false) else none), n)

end Spec

end ProxygenH3
