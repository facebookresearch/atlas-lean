/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9562Uuid.Spec

/-!
# RFC 9562 examples

Figure 1 (the example UUID), Figure 3 (the same UUID as an integer), Figure 5 (the UUIDv4
variant examples), and boundary cases of the string grammar. Every example is checked by the
kernel.
-/

set_option autoImplicit false

namespace Rfc9562.Examples

open Rfc9562

/-- Figure 1. -/
def fig1 : List Char := "f81d4fae-7dec-11d0-a765-00a0c91e6bf6".toList

/-- Figure 3: Figure 1's UUID as an unsigned integer. -/
example : (parseHexDash fig1).map BitVec.toNat = some 329800735698586629295641978511506172918 := by
  decide

/-- Figure 1 is a version 1 UUID of this specification's variant. -/
example : (parseHexDash fig1).map version = some 1 := by decide
example : (parseHexDash fig1).map variantIsRfc = some true := by decide

/-- Printing gives the same digits in uppercase. -/
example : (parseHexDash fig1).map toHexDash =
    some "F81D4FAE-7DEC-11D0-A765-00A0C91E6BF6".toList := by decide

/-- Figure 5: the four UUIDv4 examples, one per value of the variant nibble `8`, `9`, `A`, `B`. -/
example : ["00000000-0000-4000-8000-000000000000", "00000000-0000-4000-9000-000000000000",
    "00000000-0000-4000-A000-000000000000", "00000000-0000-4000-B000-000000000000"].all
      (fun s => (parseHexDash s.toList).map isV4 == some true) = true := by decide

/-- Variant nibble `C` is not this specification's variant. -/
example : (parseHexDash "00000000-0000-4000-C000-000000000000".toList).map isV4 =
    some false := by decide

/-- The grammar requires the four dashes. -/
example : parseHexDash "00000000000040008000000000000000".toList = none := by decide

/-- A dash in the wrong place is rejected. -/
example : parseHexDash "0000000-00000-4000-8000-000000000000".toList = none := by decide

/-- A non-hex character is rejected. -/
example : parseHexDash "g0000000-0000-4000-8000-000000000000".toList = none := by decide

end Rfc9562.Examples
