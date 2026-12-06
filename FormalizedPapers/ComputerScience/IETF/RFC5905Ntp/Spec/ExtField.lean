/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5905Ntp.Basic

/-!
# RFC 7822 §3: NTPv4 extension fields (RFC 5905 §7.5 as updated)

An extension field is a 16-bit Field Type, a 16-bit Length counting the whole field
(type, length, value and padding), and the Value zero-padded to a word boundary. Value
and Padding are type-specific, so a generic receiver sees one body of Length − 4 octets.
-/

namespace Ntp.Spec

/-- A framed extension field: its type and the Value-plus-Padding octets. -/
structure ExtField where
  /-- Field Type (16 bits). -/
  type : Nat
  /-- Value and Padding octets. -/
  body : List UInt8
  deriving DecidableEq, Repr

/-- The field on the wire: type, Length (whole field), body. -/
def ExtField.frame (e : ExtField) : List UInt8 :=
  beBytes 2 e.type ++ beBytes 2 (e.body.length + 4) ++ e.body

/-- Concatenated wire form of a field sequence. -/
def frames (efs : List ExtField) : List UInt8 := (efs.map ExtField.frame).flatten

/-- §7.5: Length is a multiple of 4 ("zero-padded to a word (four octets) boundary"), at
least 16 ("the minimum field length containing required fields is four words") and at
most 65532. -/
def LengthOK (len : Nat) : Prop := len % 4 = 0 ∧ 16 ≤ len ∧ len ≤ 65532

/-- Decidability of the predicate above, scoped to its namespace. -/
scoped instance (len : Nat) : Decidable (LengthOK len) := by unfold LengthOK; infer_instance

/-- §1: a legacy MAC is 24 or 20 octets, or the 4-octet crypto-NAK, which is four zero
octets (RFC 5905 §9.2). -/
def MacOK (mac : List UInt8) : Prop := mac.length = 20 ∨ mac.length = 24 ∨ mac = [0, 0, 0, 0]

/-- §7.5.1.4 without a MAC: the field that ends the packet is at least 28 octets. -/
def LastFieldOK (efs : List ExtField) : Prop :=
  (efs.getLast?.all fun e => decide (28 ≤ e.body.length + 4)) = true

/-- Decidability of the predicate above, scoped to its namespace. -/
scoped instance (efs : List ExtField) : Decidable (LastFieldOK efs) := by
  unfold LastFieldOK; infer_instance

/-- Structural reading of the octets after the header as fields `efs` then MAC `mac`
(possibly empty): field lengths per §7.5; without a MAC the last field is at least 28
octets (§7.5.1.4); a MAC has a legacy §7.5.1.3 length. Full RFC validity also depends on
each extension's own MAC policy (RFC 7822 §3), which this predicate does not model.
Padding octets are zero by the sender's rule; a receiver does not check them, and neither
does this predicate. -/
def TrailerReading (t : List UInt8) (efs : List ExtField) (mac : List UInt8) : Prop :=
  t = frames efs ++ mac ∧ (∀ e ∈ efs, e.type < 65536 ∧ LengthOK (e.body.length + 4)) ∧
  (mac = [] → LastFieldOK efs) ∧ (mac = [] ∨ MacOK mac)

/-- Decidability of the predicate above, scoped to its namespace. -/
scoped instance (t : List UInt8) (efs : List ExtField) (mac : List UInt8) :
    Decidable (TrailerReading t efs mac) := by
  unfold TrailerReading LastFieldOK LengthOK MacOK; infer_instance

end Ntp.Spec
