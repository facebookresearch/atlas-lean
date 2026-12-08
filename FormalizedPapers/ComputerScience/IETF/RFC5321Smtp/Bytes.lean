/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octets

Shared vocabulary for the RFC 5321 specification (`Smtp.Spec`). RFC 5321
counts lengths in octets (§4.5.3.1), so a byte string is a `List UInt8`.
-/

namespace Smtp

/-- A byte string. -/
abbrev Bytes := List UInt8

/-- ASCII carriage return, `%x0D` (§2.3.8). -/
def CR : UInt8 := 13
/-- ASCII line feed, `%x0A` (§2.3.8). -/
def LF : UInt8 := 10
/-- ASCII period, `%x2E` (§4.5.2). -/
def DOT : UInt8 := 46
/-- ASCII space, `%x20`. -/
def SP : UInt8 := 32
/-- ASCII horizontal tab, `%x09`. -/
def HT : UInt8 := 9
/-- The line terminator `<CRLF>` (§2.3.8). -/
def CRLF : Bytes := [CR, LF]

/-- The UTF-8 octets of a string literal. Every literal in this package is
ASCII, so each character is one octet. -/
def ascii (s : String) : Bytes := s.toByteArray.data.toList

theorem CR_ne_LF : CR ≠ LF := by decide
theorem DOT_ne_LF : DOT ≠ LF := by decide
theorem DOT_ne_CR : DOT ≠ CR := by decide

end Smtp
