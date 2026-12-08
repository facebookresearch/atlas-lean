/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`katran/lib/bpf/csum_helpers.h` (https://github.com/facebookincubator/katran, commit 847f89996a2e422623575a345979a0829833aabf):
Copyright (c) Facebook, Inc. and its affiliates. All rights reserved.
Licensed under the GNU General Public License version 2 (https://www.gnu.org/licenses/old-licenses/gpl-2.0.html).

`katran/lib/bpf/handle_icmp.h`, `katran/lib/bpf/balancer_helpers.h`, `katran/lib/bpf/pckt_encap.h` (same repository and commit):
Copyright (C) 2018-present, Facebook, Inc.
Licensed under the GNU General Public License version 2 (https://www.gnu.org/licenses/old-licenses/gpl-2.0.html).
-/

import FormalizedPapers.ComputerScience.IETF.RFC1624Checksum.Spec.Transport

/-!
# Katran checksum arithmetic (eBPF C)

Transcription of the checksum arithmetic in `katran/lib/bpf/` (`csum_helpers.h`,
`handle_icmp.h`, `balancer_helpers.h`, `pckt_encap.h`) on each function's successful path,
at the widths the C code uses. Bounds checks, header rewrites other than the checksum
fields, and return codes are not modeled. Pinned revision: katran at commit `847f89996a2e422623575a345979a0829833aabf`.

Byte order. eBPF loads and stores in host byte order and Katran runs on little-endian
hosts, so a `__u16` load of the octets `b0 b1` of a network-order field yields
`b0 + 256 * b1`. Packet fields are modeled as octet pairs; `be16` reads the network-order
value of a field and `loadLE16`/`storeLE16` are the machine's view.

Kernel helper. `bpf_csum_diff` (Linux `net/core/filter.c`) returns a one's complement
partial sum whose representative depends on the kernel version and architecture (on
x86-64, an unfolded 32-bit sum in Linux 6.12 and a 16-bit fold in Linux 7.3). Katran only folds
what it returns, and the fold depends
only on the value modulo `0xFFFF` and on whether it is zero (`Relation.csumFoldHelper_spec`),
so the GUE model below uses the plain sum. That is a modeling boundary.
-/

namespace RfcCsum.Katran

open RfcCsum.Spec

/-- Network-order value of a two-octet field. -/
def be16 (b : UInt8 × UInt8) : Nat := b.1.toNat * 256 + b.2.toNat

/-- Octets of a network-order 16-bit value. -/
def ofBe16 (n : Nat) : UInt8 × UInt8 := ((n / 256 % 256).toUInt8, (n % 256).toUInt8)

/-- Little-endian `__u16` load (the octet at the lower address is the low octet). -/
def loadLE16 (b : UInt8 × UInt8) : UInt16 := (b.1.toNat + 256 * b.2.toNat).toUInt16

/-- Little-endian `__u16` store. -/
def storeLE16 (v : UInt16) : UInt8 × UInt8 := ((v.toNat % 256).toUInt8, (v.toNat / 256).toUInt8)

/-! ## ICMP and ICMPv6 echo replies (`handle_icmp.h`) -/

/-- `send_icmp_reply` (handle_icmp.h:79-83): `icmp_hdr->type = ICMP_ECHOREPLY;` then
`icmp_hdr->checksum += 0x0008;` on the `__sum16` field (promotion to `int`, then
truncation to 16 bits). Returns the new field octets. -/
def echoReplyV4Field (field : UInt8 × UInt8) : UInt8 × UInt8 :=
  storeLE16 (loadLE16 field + 0x0008)

/-- `send_icmp6_reply` (handle_icmp.h:109-113): `icmp_hdr->icmp6_type = ICMPV6_ECHO_REPLY;`
then `icmp_hdr->icmp6_cksum -= 0x0001;`. The addresses are swapped, which leaves the
pseudo-header sum unchanged (`Spec.ipv6Pseudo_swap_sum`), and the hop limit is not covered. -/
def echoReplyV6Field (field : UInt8 × UInt8) : UInt8 × UInt8 :=
  storeLE16 (loadLE16 field - 0x0001)

/-! ## Folding (`csum_helpers.h`) -/

/-- One guarded fold of `csum_fold_helper`'s loop body (csum_helpers.h:34-35):
`if (csum >> 16) csum = (csum & 0xffff) + (csum >> 16);` on a `__u64` (the C test is
"nonzero"). -/
def foldStep (c : UInt64) : UInt64 :=
  if c >>> (16 : UInt64) = 0 then c else (c &&& (0xffff : UInt64)) + (c >>> (16 : UInt64))

/-- `csum_fold_helper` (csum_helpers.h:29-38): four guarded folds, then `return ~csum;`,
truncated to the `__u16` return type. -/
def csumFoldHelper (c : UInt64) : UInt16 :=
  (~~~(foldStep (foldStep (foldStep (foldStep c))))).toUInt16

/-- `ipv4_csum_inline` (csum_helpers.h:50-59): `*csum += *next_iph_u16++` over exactly the
first ten `__u16` words of the header (a fixed 20-octet loop), then
`*csum = csum_fold_helper(*csum)`. The callers (`create_v4_hdr`, `send_icmp_reply`) zero
the header checksum and `*csum` first and store the result into `iph->check`. -/
def ipv4CsumInline (hdr : List (UInt8 × UInt8)) (csum : UInt64) : UInt16 :=
  csumFoldHelper ((hdr.take 10).foldl (fun c w => c + (loadLE16 w).toUInt64) csum)

/-! ## TTL decrement (`balancer_helpers.h`) -/

/-- `decrement_ttl`, IPv4 branch (balancer_helpers.h:102-109): the header checksum update
`csum = iph->check + 0x0001; iph->check = (csum & 0xffff) + (csum >> 16);` (a `__u32`
assigned to the `__sum16` field). The source then decrements the TTL and returns
`XDP_DROP` when it reaches 0, so only TTL 2 and above are forwarded. -/
def decrementTtlCheck (check : UInt8 × UInt8) : UInt8 × UInt8 :=
  let csum : UInt32 := (loadLE16 check).toUInt32 + 0x0001
  storeLE16 ((csum &&& (0xffff : UInt32)) + (csum >>> (16 : UInt32))).toUInt16

/-! ## GUE outer UDP checksum (`csum_helpers.h`, `pckt_encap.h`) -/

/-- `gue_csum_v4`, `gue_csum_v6` and `gue_csum_v4_in_v6` (csum_helpers.h:233-335), in
network-word terms. The seed `~csum & 0xffff` plus the inner transport checksum `csum`
(csum_helpers.h:241-244) always sums to `0xFFFF`; then `rem_pseudo_*_header` removes the
inner pseudo-header (complemented words, csum_helpers.h:128-219), the inner IP header and
the outer UDP header (whose checksum field `create_udp_hdr` set to 0) are added, and
`add_pseudo_*_header` adds the outer pseudo-header. `csum_fold_helper` folds and
complements, and `gue_encap_v4`/`gue_encap_v6` store `csum & 0xFFFF` into `udph->check`
(pckt_encap.h:289-292, 349-352). The computation assumes, without checking, that the
inner segment's own checksum covers the inner pseudo-header. -/
def gueCsum (outerPseudo udpHdr innerHdr innerPseudo : List Nat) : Nat :=
  cpl (norm (65535 + (innerPseudo.map cpl).sum + innerHdr.sum + udpHdr.sum + outerPseudo.sum))

/-- `gue_csum` (pckt_encap.h:164-236) runs the computation only when the flow's protocol
is TCP or UDP; for an ICMP error the flow protocol is the quoted packet's
(handle_icmp.h:319, 272), so ICMP errors about TCP and UDP flows take this path. -/
def gueCsumApplies (flowProto : Nat) : Bool := flowProto == 6 || flowProto == 17

end RfcCsum.Katran
