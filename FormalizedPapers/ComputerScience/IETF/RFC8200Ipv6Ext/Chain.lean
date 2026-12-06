/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Chains of extension headers as data, and the octets that carry them.

Theorems quantify over `List Hdr`: a chain of extension headers with the
fields the walk reads.  `Hdr` carries no field for the octets the walk never
reads (option data, routing data, AH's SPI, sequence number and ICV, the
Fragment header's reserved bits and Identification).  `Hdr.Encodes` and
`ChainEncodes` relate a chain to every octet string that carries it, whatever
those octets hold, so a theorem about every chain and every octet string that
carries it is a theorem about every packet whose chain is well formed.
`encodeChain` is one such string, the canonical one, with those octets zero.
-/
import FormalizedPapers.ComputerScience.IETF.RFC8200Ipv6Ext.Spec

namespace Ipv6Ext

set_option maxRecDepth 8000

/-- One extension header, carrying the fields the walk reads. -/
inductive Hdr where
  /-- An RFC 6564 uniform-format header: Hop-by-Hop Options, Routing,
  Destination Options, Mobility, HIP, Shim6 or an experimental value. -/
  | uniform (kind : UInt8) (hdrLen : UInt8)
  /-- RFC 4302 Authentication Header, with its Payload Length octet. -/
  | ah (payloadLen : UInt8)
  /-- RFC 8200 §4.5 Fragment header. -/
  | frag (fragOff : Nat) (more : Bool)
deriving DecidableEq, Repr

namespace Hdr

/-- The Next Header value that selects this header. -/
def kind : Hdr → UInt8
  | .uniform k _ => k
  | .ah _ => Spec.AH
  | .frag _ _ => Spec.FRAGMENT

/-- The octets this header occupies. -/
def size : Hdr → Nat
  | .uniform _ l => Spec.uniformLen l
  | .ah l => Spec.ahLen l
  | .frag _ _ => Spec.fragLen

/-- A chain element is well formed when its kind is in the class its
constructor stands for, its length octet is one its own RFC allows
(`Spec.ahWellFormed`, RFC 4302 §2 and §2.2, for the Authentication Header;
`Spec.uniformLenOk`, RFC 7401 §5.1, for HIP), and its fragment offset fits in
RFC 8200 §4.5's 13 bits.  These are the length checks the walk itself makes:
it reports a header that fails one as malformed
(`Spec.walkAux_ah_malformed`, `Spec.walkAux_uniform_malformed`). -/
def wf : Hdr → Bool
  | .uniform k l => decide (Spec.classify k = .uniform) && Spec.uniformLenOk k l
  | .ah l => Spec.ahWellFormed l
  | .frag off _ => decide (off < 8192)

/-- The canonical octets of this header, given the Next Header value that
follows it: every octet the walk does not read is zero. -/
def encode (h : Hdr) (next : UInt8) : Buf :=
  match h with
  | .uniform _ l => next :: l :: List.replicate (Spec.uniformLen l - 2) 0
  | .ah l => next :: l :: List.replicate (Spec.ahLen l - 2) 0
  | .frag off more =>
    let v := off * 8 + (if more then 1 else 0)
    next :: 0 :: UInt8.ofNat (v / 256) :: UInt8.ofNat (v % 256) :: [0, 0, 0, 0]

theorem size_ge_eight (h : Hdr) : 8 ≤ h.size := by
  cases h with
  | uniform _ l => simp only [size, Spec.uniformLen]; omega
  | ah l => simp only [size, Spec.ahLen]; omega
  | frag _ _ => simp [size, Spec.fragLen]

/-- No header is longer than the largest length octet allows: 2048 octets. -/
theorem size_le (h : Hdr) : h.size ≤ 2048 := by
  cases h with
  | uniform _ l =>
    have : l.toNat < 256 := l.toNat_lt_size
    simp only [size, Spec.uniformLen]; omega
  | ah l =>
    have : l.toNat < 256 := l.toNat_lt_size
    simp only [size, Spec.ahLen]; omega
  | frag _ _ => simp [size, Spec.fragLen]

theorem encode_length (h : Hdr) (next : UInt8) : (h.encode next).length = h.size := by
  cases h with
  | uniform k l =>
    have : 8 ≤ Spec.uniformLen l := by simp only [Spec.uniformLen]; omega
    simp [encode, size, Spec.uniformLen]
    omega
  | ah l =>
    have : 8 ≤ Spec.ahLen l := by simp only [Spec.ahLen]; omega
    simp [encode, size, Spec.ahLen]
    omega
  | frag off more => simp [encode, size, Spec.fragLen]

/-- The encoded fragment offset reads back, for the offsets RFC 8200 §4.5
allows. -/
theorem frag_offset_roundtrip (off : Nat) (more : Bool) (h : off < 8192) :
    Spec.fragOffset (UInt8.ofNat ((off * 8 + (if more then 1 else 0)) / 256))
      (UInt8.ofNat ((off * 8 + (if more then 1 else 0)) % 256)) = off := by
  have hm : (if more then (1 : Nat) else 0) < 8 := by cases more <;> simp
  simp only [Spec.fragOffset, be16]
  simp
  omega

/-- The encoded M flag reads back. -/
theorem frag_more_roundtrip (off : Nat) (more : Bool) :
    Spec.moreFragments (UInt8.ofNat ((off * 8 + (if more then 1 else 0)) / 256))
      (UInt8.ofNat ((off * 8 + (if more then 1 else 0)) % 256)) = more := by
  cases more <;> simp [Spec.moreFragments] <;> omega

/-- `b` is the octets of the header `h`, followed by the Next Header value
`next`: the octets the walk reads agree with `h`, and every other octet may
hold anything.

* A uniform-format header or an Authentication Header is `next`, its length
  octet, and as many further octets as that length octet gives, of any value.
* A Fragment header is `next`, a reserved octet of any value, two octets whose
  13-bit Fragment Offset and M flag are `h`'s (the two Res bits between them
  of any value), and a 4-octet Identification of any value. -/
def Encodes : Hdr → UInt8 → Buf → Prop
  | .uniform _ l, next, b =>
    ∃ body : Buf, b = next :: l :: body ∧ body.length = Spec.uniformLen l - 2
  | .ah l, next, b =>
    ∃ body : Buf, b = next :: l :: body ∧ body.length = Spec.ahLen l - 2
  | .frag off more, next, b =>
    ∃ (r o1 o2 : UInt8) (ident : Buf), b = next :: r :: o1 :: o2 :: ident ∧
      ident.length = 4 ∧ Spec.fragOffset o1 o2 = off ∧ Spec.moreFragments o1 o2 = more

theorem encodes_length {h : Hdr} {next : UInt8} {b : Buf} (hb : h.Encodes next b) :
    b.length = h.size := by
  cases h with
  | uniform k l =>
    obtain ⟨body, rfl, hbody⟩ := hb
    have : 8 ≤ Spec.uniformLen l := by simp only [Spec.uniformLen]; omega
    simp only [List.length_cons, hbody, size]
    omega
  | ah l =>
    obtain ⟨body, rfl, hbody⟩ := hb
    have : 8 ≤ Spec.ahLen l := by simp only [Spec.ahLen]; omega
    simp only [List.length_cons, hbody, size]
    omega
  | frag o m =>
    obtain ⟨r, o1, o2, ident, rfl, hid, -, -⟩ := hb
    simp [hid, size, Spec.fragLen]

/-- The canonical encoding is one of the octet strings that carry a well-formed
header. -/
theorem encode_encodes (h : Hdr) (hwf : h.wf = true) (next : UInt8) :
    h.Encodes next (h.encode next) := by
  cases h with
  | uniform k l => exact ⟨_, rfl, by simp⟩
  | ah l => exact ⟨_, rfl, by simp⟩
  | frag o m =>
    have ho : o < 8192 := by simpa [wf] using hwf
    exact ⟨0, _, _, [0, 0, 0, 0], rfl, rfl, frag_offset_roundtrip o m ho,
      frag_more_roundtrip o m⟩

end Hdr

/-- RFC 8200 §4: "The Hop-by-Hop Options header, when present, must
immediately follow the IPv6 header."  This is the one ordering rule in §4 that
is a MUST rather than the §4.1 recommendation, and it is the only chain-level
well-formedness condition this development needs.

No theorem here takes it as a hypothesis: the results hold for any chain, one
that violates this rule included. -/
def chainWf : List Hdr → Bool
  | [] => true
  | _ :: hs => hs.all fun h => !(decide (h.kind = Spec.HOPOPTS))

/-- The Next Header value in front of a chain. -/
def nextOf : List Hdr → UInt8 → UInt8
  | [], final => final
  | h :: _, _ => h.kind

/-- The canonical octets of a whole chain, not counting the upper-layer
header: every octet the walk does not read is zero. -/
def encodeChain : List Hdr → UInt8 → Buf
  | [], _ => []
  | h :: hs, final => h.encode (nextOf hs final) ++ encodeChain hs final

/-- The octets of a chain, by header. -/
def chainSize : List Hdr → Nat
  | [] => 0
  | h :: hs => h.size + chainSize hs

theorem encodeChain_length (hs : List Hdr) (final : UInt8) :
    (encodeChain hs final).length = chainSize hs := by
  induction hs with
  | nil => simp [encodeChain, chainSize]
  | cons h t ih => simp [encodeChain, chainSize, Hdr.encode_length, ih]

/-- `b` carries the chain `hs` followed by the Next Header value `final`: it is
the octets of each header in turn, with nothing between them, each related to
its header by `Hdr.Encodes`. -/
def ChainEncodes : List Hdr → UInt8 → Buf → Prop
  | [], _, b => b = []
  | h :: hs, final, b =>
    ∃ hb rest : Buf, b = hb ++ rest ∧ h.Encodes (nextOf hs final) hb ∧
      ChainEncodes hs final rest

theorem chainEncodes_length {hs : List Hdr} {final : UInt8} {b : Buf}
    (hb : ChainEncodes hs final b) : b.length = chainSize hs := by
  induction hs generalizing b with
  | nil =>
    simp only [ChainEncodes] at hb
    simp [hb, chainSize]
  | cons h t ih =>
    obtain ⟨hb', rest, rfl, hh, ht⟩ := hb
    simp [chainSize, Hdr.encodes_length hh, ih ht]

/-- The canonical encoding of a well-formed chain carries it. -/
theorem encodeChain_encodes (hs : List Hdr) (final : UInt8)
    (hwf : ∀ h ∈ hs, h.wf = true) : ChainEncodes hs final (encodeChain hs final) := by
  induction hs with
  | nil => rfl
  | cons h t ih =>
    refine ⟨h.encode (nextOf t final), encodeChain t final, rfl, ?_, ?_⟩
    · exact Hdr.encode_encodes h (hwf h (by simp)) _
    · exact ih fun x hx => hwf x (List.mem_cons_of_mem _ hx)

/-- A chain of `n` headers is at most `2048 * n` octets. -/
theorem chainSize_le (hs : List Hdr) : chainSize hs ≤ 2048 * hs.length := by
  induction hs with
  | nil => simp [chainSize]
  | cons h t ih =>
    have := Hdr.size_le h
    simp only [chainSize, List.length_cons]
    omega

/-- Every header is at least 8 octets, so a chain has at least as many octets as headers. -/
theorem length_le_chainSize : ∀ hs : List Hdr, hs.length ≤ chainSize hs
  | [] => by simp [chainSize]
  | h :: t => by
    have := Hdr.size_ge_eight h
    have := length_le_chainSize t
    simp only [chainSize, List.length_cons]
    omega

/-- Whether the chain contains a Fragment header with a non-zero offset: such a
chain locates no upper-layer header (RFC 8200 §4.5 with RFC 7112 §5). -/
def firstNonFirstFragment : List Hdr → Bool
  | [] => false
  | .frag off _ :: hs => decide (off ≠ 0) || firstNonFirstFragment hs
  | _ :: hs => firstNonFirstFragment hs

end Ipv6Ext
