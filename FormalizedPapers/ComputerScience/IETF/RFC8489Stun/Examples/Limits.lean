/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8489Stun.Spec.Integrity

/-!
# Maximum-size bodies (executed checks)

Runtime checks on the largest bodies, not kernel proofs: 65,532 octets is too large for
`decide +kernel`. The Length field has 16 bits and is a multiple of 4 (§5), so a body has at
most 65,532 octets and at most 16,383 attributes (each at least 4 octets). These are the
inputs on which a walk that rescans the remaining body at every attribute, or a §9 pass that
rescans the remaining attributes, is quadratic.
-/

namespace StunTest.Limits

open Stun

/-- `count` attributes of type `t` with empty values, 4 octets each, written out directly
rather than with `encodeAttrs`. -/
def emptyAttrs (t count : Nat) : Bytes :=
  (List.replicate count (enc16 t ++ [0x00, 0x00])).flatten

/-- Parse the largest bodies and run the §9 pass on them; throws on a wrong result. -/
def runLimitChecks : IO Unit := do
  let body := emptyAttrs 0x8022 16383
  unless body.length = 65532 do
    throw (IO.userError "the fixture does not have 65,532 octets")
  unless (parseAttrs body).map List.length = some 16383 do
    throw (IO.userError "the largest body did not parse into 16,383 attributes")
  let msg := encodeHeader 0x0001 65532 (List.replicate 12 0x00) ++ body
  unless (parseMessage msg).map (·.2.length) = some 16383 do
    throw (IO.userError "the largest message did not parse into 16,383 attributes")
  -- The last attribute declares 4 value octets and none follow.
  let truncated := emptyAttrs 0x8022 16382 ++ [0x80, 0x22, 0x00, 0x04]
  unless truncated.length = 65532 ∧ parseAttrs truncated = none do
    throw (IO.userError "a final attribute without its value was accepted")
  -- §9: 16,382 MESSAGE-INTEGRITY-SHA256 before one MESSAGE-INTEGRITY are all processed;
  -- without the MESSAGE-INTEGRITY, only the first remains.
  let withMI := emptyAttrs 0x001C 16382 ++ emptyAttrs 0x0008 1
  unless (parseAttrs withMI).map (fun as => (processedAttrs as).length) = some 16383 do
    throw (IO.userError "the §9 pass dropped an attribute before MESSAGE-INTEGRITY")
  let withoutMI := emptyAttrs 0x001C 16382 ++ emptyAttrs 0x8022 1
  unless (parseAttrs withoutMI).map (fun as => (processedAttrs as).length) = some 1 do
    throw (IO.userError "the §9 pass kept attributes after MESSAGE-INTEGRITY-SHA256")
  IO.println "PASS 65,532-octet bodies: 16,383 attributes, truncated value rejected, §9 pass"

#eval runLimitChecks

end StunTest.Limits
