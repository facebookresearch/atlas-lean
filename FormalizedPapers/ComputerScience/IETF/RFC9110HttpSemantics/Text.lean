/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9111HttpCache.Text

/-!
# Text primitives

Field values are `List Char`; every character the specifications here accept is ASCII, so a
character is one octet. The core rules (RFC 5234 Appendix B.1, RFC 9110 §5.6) are those of the
RFC 9111 development (`Rfc9111Cache.isDigit`, `decimal`, `isDigits`, `isOWS`, `trimOWS`,
`lowerAscii`, `eqIgnoreCase`, `isTchar`, `isToken`, `splitOn` and the `cs!` literal macro); this
module adds leading-OWS removal and a digit bound.
-/

set_option autoImplicit false

namespace HttpSemantics

open Rfc9111Cache

/-- Remove leading `OWS`. -/
def dropOWS (s : List Char) : List Char := s.dropWhile isOWS

/-- Character order is code point order. -/
theorem toNat_le_of_le {c d : Char} (h : c ≤ d) : c.toNat ≤ d.toNat := Fin.mk_le_mk.mp h

/-- A digit's value is at most 9. -/
theorem digitVal_le {c : Char} (h : isDigit c = true) : digitVal c ≤ 9 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 : c.toNat ≤ ('9' : Char).toNat := toNat_le_of_le h.2
  have e9 : ('9' : Char).toNat = 57 := rfl
  have e0 : ('0' : Char).toNat = 48 := rfl
  unfold digitVal
  omega

end HttpSemantics
