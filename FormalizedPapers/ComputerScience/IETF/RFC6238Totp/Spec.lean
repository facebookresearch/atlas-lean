/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6238Totp.Text

/-!
# HOTP and TOTP (RFC 4226 §4–5, RFC 6238 §4–5)

HMAC-SHA-1 is opaque: `hmac : List UInt8 → List UInt8` is the keyed function of the
message, so the results are about counter encoding, truncation, reduction, time steps and
the validation window, not about HMAC. RFC 4226 §5.3 step 1 makes `HS` a 20-octet string;
`dt` reads octets 0–19 only. `dt`, `value`, `display`, `hotp`, `timeStep` and `totp` are the raw
functions; `hotp?`, `timeStep?` and `totp?` check the domains RFC 4226 and RFC 6238 fix (a 20-octet
`HS`, at least `minDigits` digits, a positive time step) and return `none` outside them.
-/

namespace Rfc6238.Totp

/-- RFC 4226 §5.3 `DT`: `OffsetBits` are the low-order 4 bits of `String[19]`,
`P = String[Offset]…String[Offset+3]` (high-order byte first, §5.2), and `DT` returns the
last 31 bits of `P`. -/
def dt (hs : List UInt8) : Nat :=
  let off := (hs.getD 19 0).toNat % 16
  let p := (hs.getD off 0).toNat * 2 ^ 24 + (hs.getD (off + 1) 0).toNat * 2 ^ 16 +
    (hs.getD (off + 2) 0).toNat * 2 ^ 8 + (hs.getD (off + 3) 0).toNat
  p % 2 ^ 31

/-- RFC 4226 §5.3 step 3: `D = Snum mod 10^Digit`. -/
def value (hs : List UInt8) (digit : Nat) : Nat := dt hs % 10 ^ digit

/-- `D` written with exactly `Digit` decimal digits, leading zeros kept (§5.3 "a 6-digit
code"; the Appendix C reference implementation pads to `codeDigits`). -/
def display (hs : List UInt8) (digit : Nat) : List Char :=
  padLeft digit '0' (decimal (value hs digit))

/-- RFC 4226 §5.2 and RFC 6238 §4.2: the counter is 8 octets, high-order byte first, so a
`T` beyond 32 bits is supported. A negative value is taken modulo 2^64. -/
def counterBytes (c : Int) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((c % 2 ^ 64) / 256 ^ (7 - i) % 256).toNat

/-- `HOTP(K, C) = Truncate(HMAC-SHA-1(K, C))`, with `hmac` keyed by `K`. -/
def hotp (hmac : List UInt8 → List UInt8) (c : Int) (digit : Nat) : List Char :=
  display (hmac (counterBytes c)) digit

/-- RFC 6238 §4.2: `T = floor((Current Unix time - T0) / X)`. -/
def timeStep (t0 x now : Int) : Int := Int.fdiv (now - t0) x

/-- `TOTP = HOTP(K, T)` (RFC 6238 §4.2). -/
def totp (hmac : List UInt8 → List UInt8) (t0 x now : Int) (digit : Nat) : List Char :=
  hotp hmac (timeStep t0 x now) digit

/-- RFC 6238 §5.2 and §6: a validator that checks `back` time steps backward and `fwd`
forward from the current step `t`, and that never accepts a step at or before the last
step it accepted (§5.2: "MUST NOT accept the second attempt of the OTP"). -/
def accepts (back fwd : Nat) (codeAt : Int → List Char) (t : Int) (last : Option Int)
    (code : List Char) : Prop :=
  ∃ s, t - back ≤ s ∧ s ≤ t + fwd ∧ (∀ l, last = some l → l < s) ∧ codeAt s = code

/-- RFC 6238 §5.2: "We RECOMMEND that at most one time step is allowed as the network
delay." -/
def recommendedBack : Nat := 1

/-- RFC 4226 §4 R6: "The length of the shared secret MUST be at least 128 bits." -/
def minKeyBits : Nat := 128

/-- RFC 4226 §4 R6: "We RECOMMEND a shared secret length of 160 bits." -/
def recommendedKeyBits : Nat := 160

/-- RFC 4226 §5.3: "Implementations MUST extract a 6-digit code at a minimum." -/
def minDigits : Nat := 6

/-- `HOTP(K, C)` on the RFC 4226 domain: `none` unless `HS` is 20 octets (§5.3 step 1) and
`digit` is at least `minDigits` (§5.3). -/
def hotp? (hmac : List UInt8 → List UInt8) (c : Int) (digit : Nat) : Option (List Char) :=
  let hs := hmac (counterBytes c)
  if hs.length = 20 ∧ minDigits ≤ digit then some (display hs digit) else none

theorem hotp?_eq_some {hmac : List UInt8 → List UInt8} {c : Int} {digit : Nat}
    (h : (hmac (counterBytes c)).length = 20) (hd : minDigits ≤ digit) :
    hotp? hmac c digit = some (hotp hmac c digit) := by
  simp [hotp?, hotp, h, hd]

/-- RFC 6238 §4.2's `T` for a positive time step `X` (§4.1: "X represents the time step in
seconds"); `none` when `X ≤ 0`. -/
def timeStep? (t0 x now : Int) : Option Int := if 0 < x then some (timeStep t0 x now) else none

/-- `TOTP = HOTP(K, T)` on the RFC 6238 domain: a positive time step and the HOTP domain. -/
def totp? (hmac : List UInt8 → List UInt8) (t0 x now : Int) (digit : Nat) : Option (List Char) :=
  (timeStep? t0 x now).bind fun t => hotp? hmac t digit

end Rfc6238.Totp
