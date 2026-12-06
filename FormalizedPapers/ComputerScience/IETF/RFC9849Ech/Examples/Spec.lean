/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9849Ech.Spec.RoundTrip
import FormalizedPapers.ComputerScience.IETF.RFC9849Ech.Spec.Seal

/-!
# RFC 9849 examples

The §5.1 example, the four abort conditions, the `OuterExtensions<2..254>` bounds, a round
trip, §6.1.3 padding and the §6.1 `info` prefix.
-/

namespace Rfc9849Test

open Hkdf Rfc9849.Ech

/-- An extension whose one data octet is its type. -/
def e (t : Nat) : Ext := ⟨t, [UInt8.ofNat t]⟩

/-- §5.1: "OuterExtensions may contain extensions A, B, and C, while ClientHelloOuter contains
extensions A, D, B, C, E, and F." -/
example : decode [e 43, ⟨OE, encodeTypes [1, 2, 3]⟩, e 44] [e 1, e 4, e 2, e 3, e 5, e 6] =
    some [e 43, e 1, e 2, e 3, e 44] := by decide

/-- The four abort conditions: a referenced extension missing, one referenced twice,
`encrypted_client_hello` referenced, and the wrong order. -/
example : decode [⟨OE, encodeTypes [7]⟩] [e 1] = none := by decide
example : decode [⟨OE, encodeTypes [1, 1]⟩] [e 1] = none := by decide
example : decode [⟨OE, encodeTypes [ECH]⟩] [⟨ECH, []⟩] = none := by decide
example : decode [⟨OE, encodeTypes [2, 1]⟩] [e 1, e 2] = none := by decide

/-- Two `ech_outer_extensions`, and an inner type duplicated by a reference, are refused. -/
example : decode [⟨OE, encodeTypes [1]⟩, ⟨OE, encodeTypes [2]⟩] [e 1, e 2] = none := by decide
example : decode [e 1, ⟨OE, encodeTypes [1]⟩] [e 1] = none := by decide

/-- Without `ech_outer_extensions` the block is returned when its types are distinct. -/
example : decode [e 1, e 2] [] = some [e 1, e 2] ∧ decode [e 1, e 1] [] = none := by decide

/-- `OuterExtensions<2..254>`: one type is 2 octets; an empty list, an odd length and trailing
octets are refused. -/
example : parseTypes (encodeTypes [10]) = some [10] := by decide
example : parseTypes [0] = none ∧ parseTypes [1, 0] = none ∧ parseTypes [2, 0, 10, 0] = none := by
  decide

/-- A round trip: compressing `key_share` between two other extensions. -/
example : decode (compress [e 43] [e keyShareType] [e 13]) [e 0, e keyShareType, e 16] =
    some [e 43, e keyShareType, e 13] := by decide

/-- §6.1.3 rounds up to a multiple of 32, with and without `server_name`. -/
example : padding (some 10) 100 32 = 22 + 6 ∧ padding none 100 32 = 41 + 19 := by decide
example : (100 + padding (some 10) 100 32) % 32 = 0 ∧ (100 + padding none 100 32) % 32 = 0 := by
  decide

/-- §6.1: `info` starts with `"tls ech" || 0x00`. -/
example : (echInfo [1, 2]).take 8 = [116, 108, 115, 32, 101, 99, 104, 0] := by decide +kernel

/-- §4: the `ECHConfig` framing writes version `0xfe0d` and a 16-bit length, and refuses
contents that do not fit it. -/
example : echConfigBytes [7] = some [0xfe, 0x0d, 0, 1, 7] := by decide
example : (echConfigBytes (List.replicate 65535 0)).isSome = true ∧
    echConfigBytes (List.replicate 65536 0) = none :=
  ⟨(echConfigBytes_isSome_iff _).mpr (by rw [List.length_replicate]; decide), by
    cases h : echConfigBytes (List.replicate 65536 0) with
    | none => rfl
    | some _ =>
      have := (echConfigBytes_isSome_iff _).mp (by rw [h]; rfl)
      rw [List.length_replicate] at this
      exact absurd this (by decide)⟩

/-- §6.1.5: with a zero base nonce, the second seal's nonce is the sequence number `1` in
12 octets: the first seal uses nonce `0` and advances the sequence. -/
example : secondSealNonce 12 ⟨List.replicate 16 0, List.replicate 12 0, 0,
    List.replicate 32 0⟩ =
    .ok [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by decide

/-- §6.1.5: when the second increment reaches the limit (`seq = 2^8 - 2` with a one-octet
nonce), the second seal fails instead of wrapping. -/
example : secondSealNonce 1 ⟨[], [0], 254, []⟩ = .error .messageLimitReached := by decide

end Rfc9849Test
