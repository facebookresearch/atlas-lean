/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Internet
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Transport
import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Crc

/-!
# RFC examples and test vectors

Every value below is copied from the RFC text cited (or, for the CRC check values, from
the standard CRC catalogue definition of each CRC), never from running the code under
test.
-/

namespace RfcCsumTest.Spec

open RfcCsum.Spec

/-! ## RFC 1071 §3 numerical example -/

/-- RFC 1071 §3: octets `00 01 f2 03 f4 f5 f6 f7`. -/
def rfc1071Octets : List UInt8 := [0x00, 0x01, 0xf2, 0x03, 0xf4, 0xf5, 0xf6, 0xf7]

example : words rfc1071Octets = [0x0001, 0xf203, 0xf4f5, 0xf6f7] := by decide
/-- "2ddf0 ... ddf2": the folded sum. -/
example : onesSum (words rfc1071Octets) = 0xddf2 := by decide
example : fold16 0x2ddf0 = 0xddf2 := by decide
example : checksum (words rfc1071Octets) = 0x220d := by decide
/-- §2(B) byte-swapped: "f2dd". -/
example : onesSum ((words rfc1071Octets).map swap16) = 0xf2dd := by decide
example : verifies (checksum (words rfc1071Octets) :: words rfc1071Octets) = true := by decide
/-- An odd final octet is padded with zero. -/
example : words [0x12, 0x34, 0x56] = [0x1234, 0x5600] := by decide

/-! ## RFC 1624 §4-§5 example -/

/-- The other header words sum to `0xCD7A`; `m = 0x5555`, `m' = 0x3285`. -/
example : checksum [0xCD7A, 0x5555] = 0xDD2F := by decide
example : checksum [0xCD7A, 0x3285] = 0x0000 := by decide
/-- [Eqn. 2] gives -0. -/
example : eqn2 0xDD2F 0x5555 0x3285 = 0xFFFF := by decide
/-- [Eqn. 3] gives the recomputed +0. -/
example : eqn3 0xDD2F 0x5555 0x3285 = 0x0000 := by decide
/-- §5: both verify. -/
example : verifies [0xFFFF, 0xCD7A, 0x3285] = true ∧ verifies [0x0000, 0xCD7A, 0x3285] = true := by
  decide

/-- RFC 1624 erratum 4782 (Held) says [Eqn. 3] turns `HC = 0` with an unchanged field
`0x5555` into `0xFFFF`; with end-around carry it gives `0x0000`. -/
example : eqn3 0 0x5555 0x5555 = 0 := by decide

/-! ## RFC 768 -/

example : udpField 0 = 0xFFFF ∧ udpField 0x1234 = 0x1234 := by decide
example : udpAcceptV4 [0x1234] 0 = true ∧ udpAcceptV6 [0x1234] 0 = false := by decide

/-! ## CRC-32C, RFC 3720 Appendix B.4 -/

/-- Thirty-two zero octets. -/
def zeros32 : List UInt8 := List.replicate 32 0
/-- Thirty-two octets `0xff`. -/
def ones32 : List UInt8 := List.replicate 32 0xff
/-- The octets 0 to 31, increasing. -/
def incr32 : List UInt8 := (List.range 32).map (·.toUInt8)
/-- The octets 31 down to 0. -/
def decr32 : List UInt8 := ((List.range 32).map (·.toUInt8)).reverse
/-- "An iSCSI - SCSI Read (10) Command PDU". -/
def readPdu : List UInt8 :=
  [0x01, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0x00, 0x14,
   0x00, 0x00, 0x00, 0x18, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem b4_zeros : crcOctets (crc32c zeros32) = [0xaa, 0x36, 0x91, 0x8a] := by decide +kernel
theorem b4_ones : crcOctets (crc32c ones32) = [0x43, 0xab, 0xa8, 0x62] := by decide +kernel
theorem b4_incr : crcOctets (crc32c incr32) = [0x4e, 0x79, 0xdd, 0x46] := by decide +kernel
theorem b4_decr : crcOctets (crc32c decr32) = [0x5c, 0xdb, 0x3f, 0x11] := by decide +kernel
theorem b4_read : crcOctets (crc32c readPdu) = [0x56, 0x3a, 0x96, 0xd9] := by decide +kernel

/-- The polynomial-division reading of RFC 3720 §12.1 gives the same digests. -/
theorem b4_division :
    iscsiDigest zeros32 = [0xaa, 0x36, 0x91, 0x8a] ∧
    iscsiDigest ones32 = [0x43, 0xab, 0xa8, 0x62] ∧
    iscsiDigest incr32 = [0x4e, 0x79, 0xdd, 0x46] ∧
    iscsiDigest decr32 = [0x5c, 0xdb, 0x3f, 0x11] ∧
    iscsiDigest readPdu = [0x56, 0x3a, 0x96, 0xd9] := by decide +kernel

/-- RFC 3720 §12.1: a segment extended with its CRC leaves remainder `0x1c2d19ed`. -/
theorem b4_residue :
    iscsiResidue (readPdu ++ [0x56, 0x3a, 0x96, 0xd9]) = 0x1c2d19ed ∧
    iscsiResidue (zeros32 ++ [0xaa, 0x36, 0x91, 0x8a]) = 0x1c2d19ed := by decide +kernel

/-! ## Check values ("123456789") -/

/-- The octets of "123456789", the customary CRC check input. -/
def check9 : List UInt8 := [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]

theorem check_crc32c : crc32c check9 = 0xE3069283 := by decide +kernel
theorem check_crc32 : crc32 check9 = 0xCBF43926 := by decide +kernel

end RfcCsumTest.Spec
