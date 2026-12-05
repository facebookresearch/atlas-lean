/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Message
import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.Hostname
import FormalizedPapers.ComputerScience.IETF.RFC1035DnsWire.SvcbText

/-!
# Name and message checks: RFC 1035 §4.1.4's example, limits, pointer rules, TCP framing
-/

namespace DnsWire.Examples
open DnsWire

/-- RFC 1035 §4.1.4's example message: F.ISI.ARPA at offset 20; the name FOO followed by
F.ISI.ARPA at 40, written as `FOO` and a pointer to 20; ARPA at 64 as a pointer to 26; and the
root at 92. Other octets are zero. -/
def rfc1035Example : Bytes :=
  List.replicate 20 0 ++ [1] ++ b!"F" ++ [3] ++ b!"ISI" ++ [4] ++ b!"ARPA" ++ [0] ++
  List.replicate 8 0 ++ [3] ++ b!"FOO" ++ [0xC0, 20] ++ List.replicate 18 0 ++ [0xC0, 26] ++
  List.replicate 26 0 ++ [0]

example : rfc1035Example.length = 93 := by decide
example : decodeName rfc1035Example 20 = some ([b!"F", b!"ISI", b!"ARPA"], 32) := by
  decide
example : decodeName rfc1035Example 40 =
    some ([b!"FOO", b!"F", b!"ISI", b!"ARPA"], 46) := by decide
example : decodeName rfc1035Example 64 = some ([b!"ARPA"], 66) := by decide
example : decodeName rfc1035Example 92 = some ([], 93) := by decide

/-- A label of 63 octets is accepted; a length octet of 64 has the reserved pattern `01`. -/
example : decodeName ([63] ++ List.replicate 63 97 ++ [0]) 0 =
    some ([List.replicate 63 97], 65) := by decide +kernel
example : decodeName ([64] ++ List.replicate 64 97 ++ [0]) 0 = none := by decide +kernel

/-- 255 octets in all is accepted, 256 is not (RFC 1035 §2.3.4). -/
def labels (ls : List Nat) : Name := ls.map fun n => List.replicate n 97
example : wireLen (labels [63, 63, 63, 61]) = 255 := by decide
example : decodeName (encodeName (labels [63, 63, 63, 61])) 0 =
    some (labels [63, 63, 63, 61], 255) := by decide +kernel
example : decodeName (encodeName (labels [63, 63, 63, 62])) 0 = none := by decide +kernel

/-- A pointer to itself, a forward pointer, and a pointer into the current run are rejected; a
chain of strictly earlier targets is accepted. -/
example : decodeName [0xC0, 0] 0 = none := by decide
example : decodeName [0xC0, 2, 1, 97, 0] 0 = none := by decide
example : decodeName [1, 97, 0xC0, 0] 0 = none := by decide
example : decodeName [1, 98, 0, 1, 97, 0xC0, 0, 0xC0, 3] 7 =
    some ([b!"a", b!"b"], 9) := by decide

/-- Truncated data and the reserved pattern `10`. -/
example : decodeName [3, 97, 98] 0 = none := by decide
example : decodeName [0x80, 0] 0 = none := by decide

/-- A query parses back to its question, and TCP framing puts the message after its length. -/
example : firstQuestion (query 7 [b!"example", b!"com"] 1) =
    some ⟨[b!"example", b!"com"], 1, 1⟩ := by decide
example : tcpUnframe (tcpFrame (query 7 [b!"example", b!"com"] 1)) =
    some (query 7 [b!"example", b!"com"] 1) := by decide

/-- Case-insensitive comparison (RFC 4343 §3). -/
example : nameEqCI [b!"EXAMPLE", b!"com"] [b!"example", b!"COM"] = true := by
  decide

/-! ## Scale (executed by `#guard`)

Regressions for the cost of the executable forms (`@[csimp]`, COVERAGE.md "Cost"). -/

/-- A chain of 8,191 compression pointers, each to the one before it, ending at a root octet at
offset 0: `decodeName` follows all of them in linear time. -/
def pointerChain : Bytes := [0, 0] ++ ((List.range 8191).map fun i => pointer (2 * i)).flatten

#guard decodeName pointerChain (2 * 8191) == some ([], 2 * 8191 + 2)

/-- Text of 80,001 octets with 40,000 dots. -/
def manyDots : Bytes := (List.replicate 40000 (b!"a.")).flatten ++ b!"a"

#guard (splitDots manyDots).length == 40001
#guard !decide (Hostname manyDots) && !decide (DomainText manyDots)
#guard (dotted (splitDots manyDots)).length == 80001

end DnsWire.Examples
