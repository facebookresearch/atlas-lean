/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Policy

/-! Executed large-input checks. These are runtime tests, not finite kernel proofs. -/

set_option autoImplicit false

namespace RobotsTest

open Robots

/-- Exercise the actual parser at the 500-KiB boundary without a gigantic proof term. -/
def runLimitBoundaryTests : IO Unit := do
  let budget : { n : Nat // 512000 ≤ n } := ⟨512000, by decide⟩
  let headerBytes := octets "User-agent: a\nDisallow: /\n"
  let expected := parseBytes lenientSyntax headerBytes
  for size in [511999, 512000, 512001] do
    let input := headerBytes ++ List.replicate (size - headerBytes.length) (0x20 : UInt8)
    unless input.length = size do
      throw (IO.userError "limit fixture has the wrong byte length")
    unless parseLimited lenientSyntax budget input = expected do
      throw (IO.userError s!"wrong parsing result at {size} bytes")
  let incomplete := octets "Allow: /"
  let padding := List.replicate (512000 - headerBytes.length - incomplete.length) (0x20 : UInt8)
  let input := headerBytes ++ padding ++ incomplete ++ octets "private\n"
  let truncated := parseLimited lenientSyntax budget input
  unless truncated = expected do
    throw (IO.userError "a truncated allow rule was applied")
  unless allows recommendedMatching (octets "a") truncated (octets "/other") = false do
    throw (IO.userError "the truncated rule broadened access")
  unless allows recommendedMatching (octets "a") (parseBytes lenientSyntax input)
      (octets "/private") = true do
    throw (IO.userError "the complete allow rule did not work")
  IO.println "PASS parser limit: 511999/512000/512001 bytes; truncated Allow ignored"

#eval runLimitBoundaryTests

end RobotsTest
