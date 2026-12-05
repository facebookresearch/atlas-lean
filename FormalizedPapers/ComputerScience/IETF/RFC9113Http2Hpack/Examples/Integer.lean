/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Integer

/-! RFC 7541 Appendix C.1 examples and Proxygen's integer limits. -/

set_option autoImplicit false

namespace ProxygenH2Test

attribute [local instance] ProxygenH2.decEqExcept

open ProxygenH2

/-- C.1.1: 10 with a 5-bit prefix. -/
theorem c11 : Model.decodeInteger 5 [0x0a] = .ok (10, []) := by decide

/-- C.1.2: 1337 with a 5-bit prefix. -/
theorem c12 : Model.decodeInteger 5 [0x1f, 0x9a, 0x0a] = .ok (1337, []) := by decide

/-- C.1.3: 42 starting at an octet boundary (8-bit prefix). -/
theorem c13 : Model.decodeInteger 8 [0x2a] = .ok (42, []) := by decide

/-- The largest accepted value, `2^64 - 2`, uses ten continuation octets. -/
theorem max_value :
    Model.decodeInteger 7 [0x7f, 0xff, 0xfe, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] =
      .ok (0xFFFFFFFFFFFFFFFE, []) := by decide

/-- `2^64 - 1` is a valid §5.1 encoding that exceeds Proxygen's value limit. -/
theorem max_plus_one :
    Spec.decodeInt 7 [0x7f, 0x80, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] =
      some (2 ^ 64 - 1, []) ∧
    Model.decodeInteger 7 [0x7f, 0x80, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] =
      .error .integerOverflow := by decide

/-- Eleven continuation octets of zero padding encode 127 in §5.1 but exceed the octet limit. -/
theorem zero_padding_limit :
    Spec.decodeInt 7 ([0x7f] ++ List.replicate 10 0x80 ++ [0x00]) = some (127, []) ∧
    Model.decodeInteger 7 ([0x7f] ++ List.replicate 10 0x80 ++ [0x00]) =
      .error .integerOverflow := by decide

/-- A truncated continuation is a buffer underflow, never a read past the end. -/
theorem truncated : Model.decodeInteger 5 [0x1f, 0x9a] = .error .bufferUnderflow := by decide

end ProxygenH2Test
