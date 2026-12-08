/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/codec/HTTPBinaryCodec.cpp` from Proxygen (https://github.com/meta/proxygen), commit `296a88e237ee58965518b43b3784924a59b0b794`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Spec.Bhttp
import FormalizedPapers.ComputerScience.IETF.RFC9204QpackHttp3.Model.Varint

/-!
# Proxygen's Binary HTTP framing indicator

`HTTPBinaryCodec::parseFramingIndicator` (HTTPBinaryCodec.cpp:63-89).
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Model

/-- `parseFramingIndicator`: `none` waits for more data; a value above 3 is an error (`some
none`); otherwise `(request, knownLength)` from bits 0 and 1. -/
def framing (bs : List UInt8) : Option (Option (Bool × Bool) × Nat) :=
  match decodeQuicInteger bs 8 with
  | none => none
  | some (v, n) =>
    if v > 3 then some (none, n) else some (some (v &&& 1 = 0, v &&& 2 = 0), n)

end Model

end ProxygenH3
