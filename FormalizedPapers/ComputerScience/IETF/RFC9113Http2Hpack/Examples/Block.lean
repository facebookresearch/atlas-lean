/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Block

/-! RFC 7541 Appendix C.3 and kernel-checked divergences of Proxygen's header block decoder. -/

set_option autoImplicit false

namespace ProxygenH2Test

attribute [local instance] ProxygenH2.decEqExcept

open ProxygenH2

/-- No Huffman decoding is needed by these examples. -/
def noHuff : List UInt8 → Option (List UInt8) := fun _ => none
/-- The model decoder's Huffman hook: the identity, as no example string is Huffman-coded. -/
def rawHuff : List UInt8 → List UInt8 := id

/-- Reference decoder state: an empty dynamic table, maximum size and limit 4096, no pending
size update. -/
def ctx0 : Spec.Ctx := ⟨[], 4096, 4096, none⟩
/-- Model decoder table: empty, capacity 4096. -/
def table0 : Model.Table := ⟨[], 0, 0, 4096⟩

/-- The reference decoder on a whole field block, with Proxygen's integer limits. -/
def specDecode (c : Spec.Ctx) (bs : List UInt8) : Option (List Header × Spec.Ctx) :=
  Spec.decodeBlock proxygenIntLimit noHuff c true bs

/-- The model decoder on a whole field block: table maximum 4096, 131072 uncompressed octets. -/
def modelDecode (t : Model.Table) (bs : List UInt8) : Except DecodeError (List Header × Model.Table) :=
  Model.decodeStreaming 4096 131072 rawHuff t bs

/-- The header field with name `n` and value `v`. -/
def h (n v : String) : Header := ⟨octets n, octets v⟩

/-- RFC 7541 C.3.1: the first request's field block. -/
def c31 : List UInt8 := [0x82, 0x86, 0x84, 0x41, 0x0f] ++ octets "www.example.com"
/-- The header list C.3.1 decodes to. -/
def c31Headers : List Header :=
  [h ":method" "GET", h ":scheme" "http", h ":path" "/", h ":authority" "www.example.com"]

/-- C.3.1: both decoders produce the example's header list and dynamic table. -/
theorem c31_spec : (specDecode ctx0 c31).map (·.1) = some c31Headers ∧
    (specDecode ctx0 c31).map (·.2.dyn) = some [h ":authority" "www.example.com"] := by decide +kernel

theorem c31_model : modelDecode table0 c31 =
    .ok (c31Headers, ⟨[h ":authority" "www.example.com"], 57, 1, 4096⟩) := by decide +kernel

/-- RFC 7541 C.3.2: the second request's field block. -/
def c32 : List UInt8 := [0x82, 0x86, 0x84, 0xbe, 0x58, 0x08] ++ octets "no-cache"

/-- C.3.2: index 62 refers to the entry the first request inserted. -/
theorem c32_model : (modelDecode ⟨[h ":authority" "www.example.com"], 57, 1, 4096⟩ c32) =
    .ok ([h ":method" "GET", h ":scheme" "http", h ":path" "/", h ":authority" "www.example.com",
      h "cache-control" "no-cache"],
      ⟨[h "cache-control" "no-cache", h ":authority" "www.example.com"], 110, 2, 4096⟩) := by decide +kernel

/-- Divergence (§2.3.3): index `2^32 + 2` is out of range, but Proxygen truncates the
`uint64_t` index to `uint32_t` before `isValid` and `getHeader` and decodes `:method: GET`. -/
theorem index_truncation :
    specDecode ctx0 [0xff, 0x83, 0xff, 0xff, 0xff, 0x0f] = none ∧
    modelDecode table0 [0xff, 0x83, 0xff, 0xff, 0xff, 0x0f] = .ok ([h ":method" "GET"], table0) := by
  decide +kernel

/-- Divergence (§4.2): a size update after a field representation is accepted. -/
theorem late_size_update :
    specDecode ctx0 [0x82, 0x20] = none ∧
    modelDecode table0 [0x82, 0x20] = .ok ([h ":method" "GET"], ⟨[], 0, 0, 0⟩) := by decide +kernel

/-- Divergence (RFC 9113 §4.3.1): after an acknowledged reduction of the table size, a block
that does not start with a size update is accepted instead of being a COMPRESSION_ERROR. -/
theorem missing_required_update :
    specDecode (Spec.ack 0 ⟨[h "a" "b"], 4096, 4096, none⟩) [0x82] = none ∧
    modelDecode (Model.ackTableSize 0 ⟨[h "a" "b"], 34, 1, 4096⟩).2 [0x82] =
      .ok ([h ":method" "GET"], ⟨[], 0, 0, 0⟩) := by decide +kernel

/-- Divergence (§4.2, RFC 9113 §4.3.1): after acknowledging maxima 0 and then 4096 between
blocks, the next block must first signal 0. Proxygen accepts a block whose only update is 4096,
because its table already shrank at the first acknowledgment. -/
theorem missing_smallest_update :
    specDecode (Spec.ack 4096 (Spec.ack 0 ⟨[h "a" "b"], 4096, 4096, none⟩))
      [0x3f, 0xe1, 0x1f, 0x82] = none ∧
    (specDecode (Spec.ack 4096 (Spec.ack 0 ⟨[h "a" "b"], 4096, 4096, none⟩))
      [0x20, 0x3f, 0xe1, 0x1f, 0x82]).map (·.1) = some [h ":method" "GET"] ∧
    modelDecode (Model.ackTableSize 4096 (Model.ackTableSize 0 ⟨[h "a" "b"], 34, 1, 4096⟩).2).2
      [0x3f, 0xe1, 0x1f, 0x82] = .ok ([h ":method" "GET"], ⟨[], 0, 0, 4096⟩) := by decide +kernel

/-- Divergence (RFC 9113 §8.2.1): a field name with an uppercase letter makes an HTTP/2 request
malformed, but Proxygen lowercases literal names while decoding (`HPACKHeaderName`), so the
request arrives with a valid name, and the dynamic table stores the lowercase name. -/
theorem literal_name_lowercased :
    (specDecode ctx0 [0x40, 0x01, 0x58, 0x01, 0x61]).map (·.1) = some [h "X" "a"] ∧
    modelDecode table0 [0x40, 0x01, 0x58, 0x01, 0x61] = .ok ([h "x" "a"], ⟨[h "x" "a"], 34, 1, 4096⟩) := by
  decide +kernel

/-- Divergence (§5.2): Proxygen never reports a Huffman decoding error. Octet 0x00 is the
5-bit code of `0` (Appendix B) followed by the padding `000`, which is not a prefix of EOS, so
every §5.2 decoder rejects it; Proxygen accepts the literal whatever its decoder emits. -/
theorem huffman_padding_accepted (huff : List UInt8 → Option (List UInt8))
    (huffP : List UInt8 → List UInt8) (h0 : huff [0x00] = none)
    (hP : (huffP [0x00]).length + 1 ≤ 131072) :
    Spec.decodeBlock proxygenIntLimit huff ctx0 true [0x00, 0x81, 0x00, 0x01, 0x61] = none ∧
    Model.decodeStreaming 4096 131072 huffP table0 [0x00, 0x81, 0x00, 0x01, 0x61] =
      .ok ([⟨Model.lowerAscii (huffP [0x00]), [0x61]⟩], table0) := by
  constructor
  · have hstep : Spec.step proxygenIntLimit huff ctx0 true [0x00, 0x81, 0x00, 0x01, 0x61] = none := by
      simp (config := { decide := true }) [Spec.step, Spec.decodeLiteral, Spec.decodeString,
        Spec.decodeIntLimited, Spec.decodeInt, h0, ctx0]
    rw [Spec.decodeBlock]; split <;> simp_all
  · have hd : Model.decodeHeader 4096 (131072 : UInt64).toUInt32 huffP table0
        [0x00, 0x81, 0x00, 0x01, 0x61] = .ok (some ⟨Model.lowerAscii (huffP [0x00]), [0x61]⟩, table0, []) := by
      simp (config := { decide := true }) [Model.decodeHeader, Model.decodeLiteralHeader,
        Model.decodeLiteral, Model.decodeInteger, Model.nbitMask]
    rw [Model.decodeStreaming, Model.streamLoop]
    split
    · rename_i heq; rw [hd] at heq; cases heq
    · rename_i out t' rest heq
      rw [hd] at heq; simp only [Except.ok.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hrb : (Model.realBytes ⟨Model.lowerAscii (huffP [0x00]), [0x61]⟩).toNat =
          (huffP [0x00]).length + 1 := by
        simp only [Model.realBytes, Model.lowerAscii, List.length_map, UInt32.toNat_ofNat',
          List.length_cons, List.length_nil]
        rw [Nat.min_eq_left (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [ite_eq_right (by
        simp only [Option.map_some, Option.getD_some, GT.gt, UInt64.lt_iff_toNat_lt,
          UInt32.toNat_toUInt64, UInt32.toNat_add, hrb]
        simp; omega), Model.streamLoop]; rfl

end ProxygenH2Test
