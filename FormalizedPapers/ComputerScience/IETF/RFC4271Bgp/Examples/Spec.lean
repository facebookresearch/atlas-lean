/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC4271Bgp.Spec

/-! Specification examples: OPEN and NOTIFICATION. -/

namespace BgpTest

open Bgp

/-- A message with marker, Length `len`, Type `t` and the octets after the header. -/
def msg (len : Nat) (t : UInt8) (body : Bytes) : Bytes := Spec.marker ++ enc16 len ++ t :: body

/-- An OPEN body: Version, My AS, Hold Time, BGP Identifier, Opt Parm Len, parameters. -/
def openBody (v : UInt8) (as hold id : Nat) (params : Bytes) : Bytes :=
  v :: enc16 as ++ enc16 hold ++ enc32 id ++ UInt8.ofNat params.length :: params

/-- RFC 6286 §2.2: an OPEN from an internal peer carrying the local BGP Identifier (here
10.0.0.1) has a Bad BGP Identifier. -/
theorem bgpId_local : Spec.badBgpId 167772161 true 167772161 = true := by decide +kernel

/-- §4.1: a 30-octet OPEN with Opt Parm Len 0 is one octet longer than it needs to be. -/
theorem open_padded : Spec.openPadded (msg 30 1 (openBody 4 65001 90 1 [] ++ [0])) = true := by
  decide +kernel

/-- §4.2: an Opt Parm Len of 8 in a 29-octet OPEN puts the Optional Parameters outside the
message. -/
theorem open_parameters_outside :
    Spec.optionalParameters (msg 29 1 (openBody 4 65001 90 1 [] |>.set 9 8)) = none := by
  decide +kernel

/-- §4.5: a 21-octet NOTIFICATION (Error Code 6, Error Subcode 2) carries no data. -/
theorem notification_no_data : Spec.notificationData (msg 21 3 [6, 2]) = [] := by decide +kernel

/-- §4.5: UPDATE Error Subcode 7 is listed as deprecated; 6 and 8 are in use. -/
theorem update_subcode_seven : Spec.nonDeprecatedSubcode 3 7 = false ∧ Spec.nonDeprecatedSubcode 3 6 = true ∧
    Spec.nonDeprecatedSubcode 3 8 = true := by decide +kernel

/-- RFC 7606 §5.3: a field whose last prefix is longer than 32 bits is incorrect, after a valid
`/24` or alone, and fuel that runs out before the field ends gives no result either. -/
theorem nlri_malformed_tail : Spec.nlri 4 2 [24, 192, 0, 2, 33] = none ∧ Spec.nlri 4 1 [33] = none ∧
    Spec.nlri 4 0 [33] = none ∧ Spec.nlri 4 1 [24, 192, 0, 2, 33] = none := by decide +kernel

/-- RFC 7606 §7.4: "An UPDATE message with a malformed MULTI_EXIT_DISC attribute SHALL be handled
using the approach of "treat-as-withdraw""; malformed ATOMIC_AGGREGATE and AGGREGATOR
attributes are discarded instead (§7.6, §7.7). -/
theorem med_treat_as_withdraw : Spec.rfc7606 .medLength = .treatAsWithdraw ∧
    Spec.rfc7606 .atomicAggregateLength = .attributeDiscard ∧
    Spec.rfc7606 .aggregatorLength = .attributeDiscard := ⟨rfl, rfl, rfl⟩

end BgpTest
