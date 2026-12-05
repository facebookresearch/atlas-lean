/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The specification layer: RFC 8200 §4 read as an executable function.

This module is written from the normative text alone (RFC 8200, RFC 4302,
RFC 6564, RFC 7112, and the defining RFCs of the later extension headers).

Scope: locating the upper-layer header behind a chain of IPv6 extension
headers (its protocol, and the offset where RFC 8200 §4 places it), which is
what a packet filter must do before it can apply any rule about a transport
protocol or port.  The location is not checked: the walk never reads the
upper-layer header itself.
-/
import FormalizedPapers.ComputerScience.IETF.RFC8200Ipv6Ext.Bytes

set_option maxRecDepth 8000

namespace Ipv6Ext
namespace Spec

/-! ## Next Header values

RFC 8200 §4 numbers extension headers from the IANA IP protocol numbers, and
says the IANA "IPv6 Extension Header" list decides which values are extension
headers.  §4 lists the six headers a full implementation must implement
(Hop-by-Hop Options, Fragment, Destination Options, Routing, Authentication,
Encapsulating Security Payload), and RFC 6564 §4 adds that later extension
headers use a uniform format whose second octet is the header length in
8-octet units not counting the first 8 octets. -/

/-- Hop-by-Hop Options (RFC 8200 §4.3). -/
def HOPOPTS  : UInt8 := 0
/-- Routing (RFC 8200 §4.4). -/
def ROUTING  : UInt8 := 43
/-- Fragment (RFC 8200 §4.5). -/
def FRAGMENT : UInt8 := 44
/-- Encapsulating Security Payload (RFC 4303). -/
def ESP      : UInt8 := 50
/-- Authentication Header (RFC 4302). -/
def AH       : UInt8 := 51
/-- No Next Header (RFC 8200 §4.7). -/
def NONEXT   : UInt8 := 59
/-- Destination Options (RFC 8200 §4.6). -/
def DSTOPTS  : UInt8 := 60
/-- Mobility Header (RFC 6275). -/
def MH       : UInt8 := 135
/-- Host Identity Protocol (RFC 7401). -/
def HIP      : UInt8 := 139
/-- Shim6 (RFC 5533). -/
def SHIM6    : UInt8 := 140
/-- Experimental value 253 (RFC 4727). -/
def EXP253   : UInt8 := 253
/-- Experimental value 254 (RFC 4727). -/
def EXP254   : UInt8 := 254

/-- TCP, an upper-layer protocol. -/
def TCP    : UInt8 := 6
/-- UDP, an upper-layer protocol. -/
def UDP    : UInt8 := 17
/-- ICMPv6, an upper-layer protocol. -/
def ICMPV6 : UInt8 := 58

/-- How RFC 8200 §4 treats one Next Header value.

* `uniform` — an extension header in the RFC 6564 uniform format: the first
  octet is the next header and the second is the length in 8-octet units not
  counting the first 8 octets.  Hop-by-Hop Options (RFC 8200 §4.3), Routing
  (§4.4), Destination Options (§4.6), and the later extension headers
  Mobility, HIP, Shim6 and the two experimental values.
* `ah` — Authentication Header; its length octet is in 4-octet units minus 2
  (RFC 4302 §2.2), not the uniform format.
* `fragment` — Fragment header (§4.5): a fixed 8 octets whose second octet is
  reserved, and which carries the 13-bit Fragment Offset.
* `esp` — Encapsulating Security Payload (RFC 4303): its Next Header field is in the
  trailer after the payload (§2.6), and the payload is encrypted unless the Security
  Association uses NULL encryption (§3.2), so a walk without that association cannot
  step past it.
* `noNext` — the "No Next Header" value 59 (§4.7): there is no upper-layer
  header.
* `upper` — not an extension header, so RFC 8200 §4 says the next item in the
  packet is the corresponding upper-layer header. -/
inductive Class where
  /-- An RFC 6564 uniform-format extension header. -/
  | uniform
  /-- The Authentication Header. -/
  | ah
  /-- The Fragment header. -/
  | fragment
  /-- Encapsulating Security Payload. -/
  | esp
  /-- No Next Header (59). -/
  | noNext
  /-- Not an extension header: an upper-layer header follows. -/
  | upper
deriving DecidableEq, Repr

/-- The extension-header values whose second octet is a length in 8-octet
units not counting the first 8.

Hop-by-Hop Options, Routing and Destination Options have that layout in
RFC 8200 §4.3, §4.4 and §4.6.  §4.3 defines Hdr Ext Len as "8-bit unsigned
integer.  Length of the Hop-by-Hop Options header in 8-octet units, not
including the first 8 octets.", and §4.4 and §4.6 say the same of the Routing
and Destination Options headers.  The later values are not covered by
RFC 6564 — §4 of that document binds extension headers defined after it, and
Mobility, HIP and Shim6 all predate or sit outside it — so each one's own
definition is the authority, and each states the same rule:

* RFC 6275 §6.1.1, the Mobility Header's Header Len: "8-bit unsigned integer,
  representing the length of the Mobility Header in units of 8 octets,
  excluding the first 8 octets."
* RFC 7401 §5.1, HIP: "The Header Length field contains the combined length of
  the HIP Header and HIP parameters in 8-byte units, excluding the first
  8 bytes."
* RFC 5533 §5.1, Shim6's Hdr Ext Len: "8-bit unsigned integer.  Length of the
  Shim6 header in 8-octet units, not including the first 8 octets."

The experimental values 253 and 254 (RFC 4727) have no defined layout;
RFC 6564 §4 is the reason to expect the uniform one, and that expectation is
an assumption here, not a proved fact. -/
def uniformValues : List UInt8 :=
  [HOPOPTS, ROUTING, DSTOPTS, MH, HIP, SHIM6, EXP253, EXP254]

/-- The class of a Next Header value. -/
def classify (nh : UInt8) : Class :=
  if u8eq nh FRAGMENT then .fragment
  else if u8eq nh AH then .ah
  else if u8eq nh ESP then .esp
  else if u8eq nh NONEXT then .noNext
  else if u8mem nh uniformValues then .uniform
  else .upper

/-- An extension header, in RFC 8200 §4's sense: one of the values the IANA
"IPv6 Extension Header" list names. -/
def isExtHdr (nh : UInt8) : Bool :=
  match classify nh with
  | .upper | .noNext => false
  | _ => true

/-! ## Header lengths -/

/-- The length of a uniform-format header, from its length octet.  RFC 6564 §4
defines Hdr Ext Len as "8-bit unsigned integer.  Length of the extension
header in 8-octet units, not including the first 8 octets." -/
def uniformLen (hdrLen : UInt8) : Nat := (hdrLen.toNat + 1) * 8

/-- The length of an Authentication Header, from its Payload Length octet.
RFC 4302 §2.2: "This 8-bit field specifies the length of AH in 32-bit words
(4-byte units), minus "2"." -/
def ahLen (payloadLen : UInt8) : Nat := (payloadLen.toNat + 2) * 4

/-- Whether an AH Payload Length octet is one RFC 4302 allows in IPv6.

RFC 4302 §2.2: "For IPv6, the total length of the header must be a multiple
of 8-octet units."  RFC 4302 §2 lists the fields in front of the Integrity
Check Value, Next Header (1 octet), Payload Len (1), RESERVED (2), SPI (4) and
the low-order 32 bits of the sequence number (4), and says "All the fields
described here are mandatory; i.e., they are always present in the AH
format", so the header is at least 12 octets.  The smallest Payload Length
that satisfies both is 2, a 16-octet header; 0 (8 octets) and 1 (12 octets)
do not.  The walk reports an Authentication Header whose Payload Length fails
this check as `Outcome.malformed`. -/
def ahWellFormed (payloadLen : UInt8) : Bool :=
  decide (ahLen payloadLen % 8 = 0 ∧ 12 ≤ ahLen payloadLen)

/-- Whether the length octet of a uniform-format header with Next Header value
`nh` is one that header's own RFC allows.

Of these headers, only HIP sets a floor that holds for every header of its
kind.  RFC 7401 §5.1: "Since all HIP headers MUST contain the sender's and receiver's
HIT fields, the minimum value for this field is 4".  The other uniform headers
allow every value, 0 (an 8-octet header) included: RFC 8200 §4.3, §4.4 and
§4.6 size the options or type-specific data only so that the header "is an
integer multiple of 8 octets long"; RFC 6275 §6.1.2 says of a Binding Refresh
Request without options that "the Header Len field will be set to 0"; and
RFC 5533 §5.3 says "The Shim6 headers must be a multiple of 8 octets; hence,
the minimum size is 8 octets."  Floors that depend on a message type (RFC 6275
§9.2, RFC 5533 §5.4 onward) or a routing type need a field the walk does not
read, and are not checked here.  The walk reports a header that fails this
check as `Outcome.malformed`. -/
def uniformLenOk (nh hdrLen : UInt8) : Bool :=
  !(u8eq nh HIP) || decide (4 ≤ hdrLen.toNat)

/-- RFC 8200 §4.5: the Fragment header is a fixed 8 octets, one 32-bit word of
Next Header, Reserved, Fragment Offset, Res and M, and one of Identification;
its second octet is "8-bit reserved field.  Initialized to zero for
transmission; ignored on reception." rather than a length. -/
def fragLen : Nat := 8

/-- RFC 8200 §4.5: the 13-bit Fragment Offset, from the two octets after the
Next Header and Reserved octets. -/
def fragOffset (o1 o2 : UInt8) : Nat := be16 o1 o2 / 8

/-- RFC 8200 §4.5: the M flag, the low bit of the same pair.  The walk does not
read it; it is here because the Fragment header's encoding in `Hdr` carries
it. -/
def moreFragments (_o1 o2 : UInt8) : Bool := decide (o2.toNat % 2 = 1)

/-! ## The walk

RFC 8200 §4: "When processing a sequence of Next Header values in a packet,
the first one that is not an extension header indicates that the next item in
the packet is the corresponding upper-layer header."  §4 also requires the
headers to be processed strictly in order.

The walk is parameterised by a chain-length bound, because packet walkers in
practice impose one; RFC 8200 itself imposes none, so `walkRfc` runs the walk
with enough fuel to finish. -/

/-- Why the walk locates no upper-layer header. -/
inductive NoL4 where
  /-- RFC 8200 §4.5 with RFC 7112 §5: only the first fragment carries the
  upper-layer header; a fragment with a non-zero Fragment Offset carries a later
  piece of the Fragmentable Part at this point, so no upper-layer header begins
  here, although the Fragment header's Next Header field still names the type of
  the Fragmentable Part's initial header. -/
  | nonFirstFragment
  /-- RFC 8200 §4.7: Next Header 59 says there is nothing after this header. -/
  | noNextHeader
  /-- The walk stops at ESP: its Next Header field sits in the trailer after a payload that
  is encrypted unless the Security Association uses NULL encryption (RFC 4303 §2.6, §3.2),
  so the walk cannot locate an upper-layer header there, although one may follow. -/
  | stoppedAtEsp
deriving DecidableEq, Repr

/-- The result of walking the chain. -/
inductive Outcome where
  /-- The walk locates an upper-layer header of this protocol at this octet
  offset: RFC 8200 §4 says the first Next Header value that is not an extension
  header "indicates that the next item in the packet is the corresponding
  upper-layer header".  The location is a candidate, not checked: the walk does
  not read past this offset, so it does not check that the packet carries any
  octet of that header (the offset may be the end of the packet); validating
  the upper-layer header is out of scope. -/
  | l4 (proto : UInt8) (off : Nat)
  /-- The walk locates no upper-layer header; `NoL4` says why. -/
  | noL4 (reason : NoL4)
  /-- An octet the walk must read is not present in the packet. -/
  | truncated
  /-- The header that begins at this octet offset, selected by this Next Header
  value, carries a length octet its own RFC rules out (`ahWellFormed`,
  `uniformLenOk`), so the walk does not step past it. -/
  | malformed (nexthdr : UInt8) (off : Nat)
  /-- The bound was reached while the chain was still in extension headers.
  RFC 8200 imposes no such bound; it is the bound a walker chooses. -/
  | overBound (nexthdr : UInt8) (off : Nat)
deriving DecidableEq, Repr

/-- The walk over the suffix `s` of the packet that begins at offset `off`.

A header must be present in full before the walk steps past it: RFC 8200 §4
describes a chain carried by the packet, so a chain that runs off the end does
not locate an upper-layer header.  The walk never reads past the chain: `l4`
reports the protocol and the candidate offset without checking the upper-layer
header.  A
length octet the header's own RFC rules out
(`ahWellFormed`, `uniformLenOk`) yields `malformed` at that header's offset;
the walk checks it as soon as it has read it, before it checks that the header
is present in full.

Work: each step reads at most the first four octets of `s` and then steps over
the header with `dropExact`, which visits that header's octets and no others
(fewer when the header runs off the end, and then the walk stops); the next
step starts on the octets after the header.  Every octet of `s` is therefore
visited by at most one step, a constant number of times, and every step but
the last consumes at least 8 octets, so there are at most `s.length / 8 + 1`
steps and the walk takes time linear in `s.length`.  No step computes the
length of the rest of the packet. -/
def walkAux : Buf → Nat → UInt8 → Nat → Outcome
  | _, off, nh, 0 =>
    -- The bound is reached, but a value that ends the chain still ends it:
    -- `overBound` is for a chain still in extension headers.
    match classify nh with
    | .upper => .l4 nh off
    | .noNext => .noL4 .noNextHeader
    | .esp => .noL4 .stoppedAtEsp
    | _ => .overBound nh off
  | s, off, nh, fuel + 1 =>
    match classify nh with
    | .upper => .l4 nh off
    | .noNext => .noL4 .noNextHeader
    | .esp => .noL4 .stoppedAtEsp
    | .fragment =>
      match read4 s, dropExact fragLen s with
      | some (n, _, o1, o2), some rest =>
        if decide (fragOffset o1 o2 ≠ 0) then .noL4 .nonFirstFragment
        else walkAux rest (off + fragLen) n fuel
      | _, _ => .truncated
    | .ah =>
      match read2 s with
      | some (n, l) =>
        if ahWellFormed l then
          match dropExact (ahLen l) s with
          | some rest => walkAux rest (off + ahLen l) n fuel
          | none => .truncated
        else .malformed nh off
      | none => .truncated
    | .uniform =>
      match read2 s with
      | some (n, l) =>
        if uniformLenOk nh l then
          match dropExact (uniformLen l) s with
          | some rest => walkAux rest (off + uniformLen l) n fuel
          | none => .truncated
        else .malformed nh off
      | none => .truncated

/-- Walk the chain of a packet `b` whose first Next Header value is `nh` and
whose first header begins at `base`, stopping after `limit` headers. -/
def walk (b : Buf) (base : Nat) (nh : UInt8) (limit : Nat) : Outcome :=
  walkAux (b.drop base) base nh limit

/-- RFC 8200 bounds the chain only by the packet: every extension header this
walk steps over is at least 8 octets, so the packet's own length is enough
fuel.  Computing that length is one pass over the packet, so this walk is
linear in the packet length too. -/
def walkRfc (b : Buf) (base : Nat) (nh : UInt8) : Outcome :=
  walk b base nh (b.length + 1)

/-! ## Characterisation lemmas -/

/-- Checked over every octet value. -/
theorem classify_upper_iff_octet : ∀ n, n < 256 →
    (classify (UInt8.ofNat n) = .upper ↔
      (isExtHdr (UInt8.ofNat n) = false ∧ UInt8.ofNat n ≠ NONEXT)) := by decide

theorem classify_upper_iff (nh : UInt8) :
    classify nh = .upper ↔ (isExtHdr nh = false ∧ nh ≠ NONEXT) := by
  simpa [UInt8.ofNat_toNat] using classify_upper_iff_octet nh.toNat nh.toNat_lt_size

/-- The extension-header values, enumerated: exactly the IANA IPv6 Extension
Header list this development formalises (README.md). -/
theorem isExtHdr_octet : ∀ n, n < 256 →
    (isExtHdr (UInt8.ofNat n) = true ↔
      n = 0 ∨ n = 43 ∨ n = 44 ∨ n = 50 ∨ n = 51 ∨ n = 60 ∨ n = 135 ∨ n = 139 ∨
      n = 140 ∨ n = 253 ∨ n = 254) := by decide

/-- The walk locates an upper-layer header only at a Next Header value that
RFC 8200 §4 says is not an extension header. -/
theorem l4_not_ext {s : Buf} {off : Nat} {nh : UInt8} {fuel : Nat}
    {p : UInt8} {o : Nat} (h : walkAux s off nh fuel = .l4 p o) :
    isExtHdr p = false := by
  induction fuel generalizing s off nh with
  | zero =>
    rw [walkAux] at h
    cases hc : classify nh <;> rw [hc] at h <;> simp only [reduceCtorEq] at h
    obtain ⟨rfl, -⟩ := Outcome.l4.inj h
    rw [isExtHdr, hc]
  | succ n ih =>
    rw [walkAux] at h
    cases hc : classify nh <;> rw [hc] at h <;> simp only [reduceCtorEq] at h
    · repeat' (first | exact ih h | (split at h <;> try simp only [reduceCtorEq] at h))
    · repeat' (first | exact ih h | (split at h <;> try simp only [reduceCtorEq] at h))
    · repeat' (first | exact ih h | (split at h <;> try simp only [reduceCtorEq] at h))
    · obtain ⟨rfl, -⟩ := Outcome.l4.inj h
      rw [isExtHdr, hc]

/-- A non-first fragment never yields an upper-layer header. -/
theorem nonFirstFragment_no_l4
    {s : Buf} {off : Nat} {fuel : Nat} {n r o1 o2 : UInt8} {rest : Buf}
    (hs : s = n :: r :: o1 :: o2 :: rest) (hlen : fragLen ≤ s.length)
    (hoff : fragOffset o1 o2 ≠ 0) :
    walkAux s off FRAGMENT (fuel + 1) = .noL4 .nonFirstFragment := by
  have hd : dropExact fragLen s = some (s.drop fragLen) := by
    simp [dropExact_eq, hlen]
  subst hs
  rw [walkAux, show classify FRAGMENT = Class.fragment from rfl]
  simp only [read4_cons, hd]
  simp [hoff]

/-- RFC 4302 §2, §2.2: the walk does not step past an Authentication Header
whose Payload Length is not one RFC 4302 allows in IPv6; it reports the header
as malformed at its own offset, whatever follows it. -/
theorem walkAux_ah_malformed
    {s : Buf} {off : Nat} {fuel : Nat} {n l : UInt8} {rest : Buf}
    (hs : s = n :: l :: rest) (hl : ahWellFormed l = false) :
    walkAux s off AH (fuel + 1) = .malformed AH off := by
  subst hs
  rw [walkAux, show classify AH = Class.ah from rfl]
  simp [read2_cons, hl]

/-- RFC 7401 §5.1: the walk does not step past a uniform-format header whose
length octet its own RFC rules out (a HIP Header Length below 4); it reports
the header as malformed at its own offset, whatever follows it. -/
theorem walkAux_uniform_malformed
    {s : Buf} {off : Nat} {fuel : Nat} {k n l : UInt8} {rest : Buf}
    (hk : classify k = .uniform) (hs : s = n :: l :: rest)
    (hl : uniformLenOk k l = false) :
    walkAux s off k (fuel + 1) = .malformed k off := by
  subst hs
  rw [walkAux, hk]
  simp [read2_cons, hl]

/-- The HIP case of `uniformLenOk`: a HIP header is accepted exactly when its
Header Length is at least 4 (RFC 7401 §5.1). -/
theorem uniformLenOk_hip (l : UInt8) : uniformLenOk HIP l = decide (4 ≤ l.toNat) := by
  simp [uniformLenOk, u8eq]

/-- The floor is HIP's alone: for any other Next Header value, every length
octet passes `uniformLenOk`. -/
theorem uniformLenOk_of_ne_hip {k : UInt8} (hk : k ≠ HIP) (l : UInt8) :
    uniformLenOk k l = true := by
  simp [uniformLenOk, u8eq, hk]

/-- Which AH Payload Length octets are well formed: the even ones from 2 up,
checked over every octet value. -/
theorem ahWellFormed_octet : ∀ n, n < 256 →
    (ahWellFormed (UInt8.ofNat n) = true ↔ 2 ≤ n ∧ n % 2 = 0) := by decide

/-! ## Boundary cases of the length checks

Each buffer starts at the header the first Next Header value selects; the
octets the walk does not read are zero unless the example says otherwise.  No
buffer carries upper-layer octets: `l4` reports the protocol and the candidate
offset without reading past the chain. -/

/-- An Authentication Header with Payload Length 0 claims 8 octets, fewer than
its 12 octets of fixed fields: malformed, although 8 octets are present and an
upper-layer value follows. -/
example : walkRfc [TCP, 0, 0, 0, 0, 0, 0, 0] 0 AH = .malformed AH 0 := by decide

/-- Payload Length 1 claims 12 octets, the fixed fields with no Integrity Check
Value, which is not a multiple of 8 octets: malformed in IPv6. -/
example : walkRfc (TCP :: 1 :: List.replicate 10 0) 0 AH = .malformed AH 0 := by decide

/-- Payload Length 2, a 16-octet header, is the smallest well-formed one. -/
example : walkRfc (TCP :: 2 :: List.replicate 14 0) 0 AH = .l4 TCP 16 := by decide

/-- Payload Length 3 claims 20 octets, not a multiple of 8: malformed. -/
example : walkRfc (TCP :: 3 :: List.replicate 18 0) 0 AH = .malformed AH 0 := by decide

/-- RFC 4302 §2.2's own example: a 96-bit Integrity Check Value gives Payload
Length 4, a 24-octet header. -/
example : walkRfc (TCP :: 4 :: List.replicate 22 0) 0 AH = .l4 TCP 24 := by decide

/-- A well-formed Payload Length still needs the whole header: 15 of 16
octets is truncated. -/
example : walkRfc (TCP :: 2 :: List.replicate 13 0) 0 AH = .truncated := by decide

/-- The length octet is checked before the header's presence: Payload Length 0
with only the two octets read is malformed, not truncated. -/
example : walkRfc [TCP, 0] 0 AH = .malformed AH 0 := by decide

/-- A malformed header deeper in the chain is reported at its own offset: a
Hop-by-Hop Options header (8 octets) followed by an AH with Payload Length 0. -/
example :
    walkRfc ([AH, 0, 1, 4, 0, 0, 0, 0] ++ [TCP, 0, 0, 0, 0, 0, 0, 0]) 0 HOPOPTS
      = .malformed AH 8 := by decide

/-- A HIP header with Header Length 3 (32 octets) cannot hold both HITs:
malformed. -/
example : walkRfc (NONEXT :: 3 :: List.replicate 30 0) 0 HIP = .malformed HIP 0 := by
  decide

/-- Header Length 4, a 40-octet HIP header, is the smallest the walk steps
over; RFC 7401 §5.1 describes processing only for Next Header 59. -/
example : walkRfc (NONEXT :: 4 :: List.replicate 38 0) 0 HIP = .noL4 .noNextHeader := by
  decide

/-- The same 40-octet HIP header followed by an upper-layer value: the walk
reports it just past the header. -/
example : walkRfc (TCP :: 4 :: List.replicate 38 0) 0 HIP = .l4 TCP 40 := by decide

/-- One octet short of Header Length 4's 40 octets: truncated. -/
example : walkRfc (TCP :: 4 :: List.replicate 37 0) 0 HIP = .truncated := by decide

/-- The floor is HIP's alone: a Destination Options header with Hdr Ext Len 0
(8 octets) is stepped over. -/
example : walkRfc (TCP :: 0 :: List.replicate 6 0) 0 DSTOPTS = .l4 TCP 8 := by decide

/-- Octets the walk does not read may hold anything: a Hop-by-Hop Options
header carrying a PadN option (type 1, four octets of data), then a first
fragment (offset 0, M set) whose Reserved octet, Res bits and Identification
are non-zero; the walk reaches TCP at offset 16. -/
example :
    walkRfc ([FRAGMENT, 0, 1, 4, 0, 0, 0, 0] ++ [TCP, 255, 0, 7, 1, 2, 3, 4]) 0 HOPOPTS
      = .l4 TCP 16 := by decide

end Spec
end Ipv6Ext
