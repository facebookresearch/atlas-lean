/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6238Totp.Spec

/-!
# RFC 4226 and RFC 6238 test vectors

RFC 4226 §5.4 and Appendix D and RFC 6238 Appendix B. HMAC is opaque, so a vector's HMAC
output is supplied from the RFC.
-/

namespace Rfc6238Test

open Rfc6238.Totp

/-- The value of a hexadecimal digit. -/
def hexValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if c.isLower then c.toNat - 87 else c.toNat - 55

/-- Octets from pairs of hexadecimal digits; a final unpaired digit is dropped. -/
def hexPairs : List Char → List UInt8
  | a :: b :: rest => UInt8.ofNat (hexValue a * 16 + hexValue b) :: hexPairs rest
  | _ => []

/-- Octets from a hexadecimal string. -/
def hex (s : String) : List UInt8 := hexPairs (lit s)

/-! ## RFC 4226 -/

/-- §5.4: offset 0xa, `P = 0x50ef7f19`, six digits 872921. -/
example : dt (hex "1f8698690e02ca16618550ef7f19da8e945b555a") = 0x50ef7f19 := by decide
example : display (hex "1f8698690e02ca16618550ef7f19da8e945b555a") 6 = (lit "872921") := by decide

/-- Appendix D, Tables 1 and 2: HMAC-SHA-1(secret, count), truncated value and HOTP. -/
def appendixD : List (Nat × String × Nat × String) :=
  [(0, "cc93cf18508d94934c64b65d8ba7667fb7cde4b0", 1284755224, "755224"),
   (1, "75a48a19d4cbe100644e8ac1397eea747a2d33ab", 1094287082, "287082"),
   (2, "0bacb7fa082fef30782211938bc1c5e70416ff44", 137359152, "359152"),
   (3, "66c28227d03a2d5529262ff016a1e6ef76557ece", 1726969429, "969429"),
   (4, "a904c900a64b35909874b33e61c5938a8e15ed1c", 1640338314, "338314"),
   (5, "a37e783d7b7233c083d4f62926c7a25f238d0316", 868254676, "254676"),
   (6, "bc9cd28561042c83f219324d3c607256c03272ae", 1918287922, "287922"),
   (7, "a4fb960c0bc06e1eabb804e5b397cdc4b45596fa", 82162583, "162583"),
   (8, "1b3c89f65e6c9e883012052823443f048b4332db", 673399871, "399871"),
   (9, "1637409809a679dc698207310c8c7fc07290d9e5", 645520489, "520489")]

example : appendixD.all (fun r => dt (hex r.2.1) == r.2.2.1) = true := by decide
example : appendixD.all (fun r => display (hex r.2.1) 6 == lit r.2.2.2) = true := by decide

/-- HMAC-SHA-1 keyed by the Appendix D secret on the counters it lists. -/
def hmacD (msg : List UInt8) : List UInt8 :=
  match appendixD.find? (fun r => decide (counterBytes r.1 = msg)) with
  | some r => hex r.2.1
  | none => []

example : appendixD.all (fun r => hotp hmacD r.1 6 == lit r.2.2.2) = true := by decide

/-- The checked forms: the Appendix D values on the RFC domain, and `none` for fewer than six
digits, for an `HS` that is not 20 octets, and for a time step that is not positive. -/
example : appendixD.all (fun r => hotp? hmacD r.1 6 == some (lit r.2.2.2)) = true := by decide
example : hotp? hmacD 0 5 = none ∧ hotp? hmacD 10 6 = none := by decide
example : timeStep? 0 0 59 = none ∧ timeStep? 0 30 59 = some 1 := by decide

/-! ## RFC 6238 Appendix B -/

/-- Unix time and the hexadecimal `T` of Table 1 (`X = 30`, `T0 = 0`). -/
def appendixB : List (Int × String) :=
  [(59, "0000000000000001"), (1111111109, "00000000023523EC"), (1111111111, "00000000023523ED"),
   (1234567890, "000000000273EF07"), (2000000000, "0000000003F940AA"),
   (20000000000, "0000000027BC86AA")]

example : appendixB.all (fun r => counterBytes (timeStep 0 30 r.1) == hex r.2) = true := by
  decide

/-- §4.2: T = 1 at 59 s and T = 2 at 60 s. -/
example : timeStep 0 30 59 = 1 ∧ timeStep 0 30 60 = 2 := by decide

/-- Table 1, 59 s, SHA1, eight digits: 94287082, from the Appendix D HMAC of counter 1 (the
same secret). -/
example : totp hmacD 0 30 59 8 = (lit "94287082") := by decide

end Rfc6238Test
