/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint

/-!
# Chunked Oblivious HTTP messages: the chunk framing

draft-ietf-ohai-chunked-ohttp-08 extends Oblivious HTTP (RFC 9458) with chunked messages. After
its prefix (the header and encapsulated key of a request, §4; the nonce of a response, §5), a
chunked message is a sequence of non-final chunks, each a QUIC variable-length integer (RFC 9000
§16) giving its length, at least 1, and that many protected bytes; then a length of 0 and the final
chunk, which runs to the end of the outer stream. This module is that framing; the HPKE and AEAD
protection of the chunks (§6) is outside it.

Lengths are read by `readLength`, which is the merged RFC 9000 development's `Quic.Spec.readVarint`
(`readLength_eq`) but takes time in proportion to the bytes it reads rather than to the whole
remaining stream. `encodeStream` is the framing a sender writes, with minimal length encodings, so
the final chunk's length is the single byte `0x00`; `parse` reads a complete stream, ending the
chunks at a length whose value is 0 in any encoding, since RFC 9000 §16 allows non-minimal ones.
-/

namespace ChunkedOhttp

open Quic.Spec

/-- An octet string. -/
abbrev Bytes := List UInt8

/-- RFC 9000 §16 and Appendix A.1, reading only the bytes the first byte announces: the value and
the unread rest, or `none` when the input is shorter. -/
def readLength : Bytes → Option (Nat × Bytes)
  | [] => none
  | v :: data =>
    let length := 1 <<< (v.toNat >>> 6)
    let body := data.take (length - 1)
    if body.length < length - 1 then none
    else some (body.foldl (fun v b => (v <<< 8) + b.toNat) (v.toNat &&& 0x3f),
      data.drop (length - 1))

/-- `readLength` is `Quic.Spec.readVarint`. -/
theorem readLength_eq (s : Bytes) : readLength s = readVarint s := by
  cases s with
  | nil => rfl
  | cons v data =>
    simp only [readLength, readVarint, List.length_take]
    congr 1
    apply propext
    omega

/-- A length that decodes leaves a strictly shorter rest. -/
theorem readLength_rest_lt {s rest : Bytes} {n : Nat} (h : readLength s = some (n, rest)) :
    rest.length < s.length := by
  rw [readLength_eq] at h
  obtain ⟨k, -, rfl⟩ := (readVarint_eq_some_iff _ _ _).1 h
  have : 0 < (encodeVarint k n).length := by
    rw [encodeVarint, length_bigEndian]; exact Nat.pow_pos (by decide)
  simp only [List.length_append]; omega

/-- The minimal encoding of a length (RFC 9000 §16, Table 4). -/
def encodeLength (n : Nat) : Bytes := encodeVarint (minimalTwoMsb n) n

/-- Non-final chunks, each its length then its bytes. -/
def encodeChunks (cs : List Bytes) : Bytes := cs.flatMap fun c => encodeLength c.length ++ c

/-- A whole chunked stream after the prefix: the non-final chunks, a zero length, the final
chunk. -/
def encodeStream (cs : List Bytes) (fin : Bytes) : Bytes := encodeChunks cs ++ 0 :: fin

/-- Non-final chunks a sender may frame: nonempty (§4, §5: `Length (i) = 1..`) and of a length
a QUIC varint can encode. -/
def ChunksOk (cs : List Bytes) : Prop := ∀ c ∈ cs, 0 < c.length ∧ c.length < 2 ^ 62

/-- The reader's loop: `acc` holds the non-final chunks read so far, newest first. `fuel` bounds
the number of chunks; `parse` passes one more than the input length, and every chunk consumes at
least one byte. -/
def parseGo : Nat → List Bytes → Bytes → Option (List Bytes × Bytes)
  | 0, _, _ => none
  | fuel + 1, acc, s =>
    match readLength s with
    | none => none
    | some (n, rest) =>
      if n = 0 then some (acc.reverse, rest)
      else
        let c := rest.take n
        if c.length = n then parseGo fuel (c :: acc) (rest.drop n) else none

/-- Reads a complete stream after the prefix: the non-final chunks and the final chunk, or
`none` when it is truncated. -/
def parse (s : Bytes) : Option (List Bytes × Bytes) := parseGo (s.length + 1) [] s

/-- A length whose value is 0, in any encoding, ends the chunks. -/
theorem parseGo_zero {s rest : Bytes} (h : readLength s = some (0, rest)) (fuel : Nat)
    (acc : List Bytes) : parseGo (fuel + 1) acc s = some (acc.reverse, rest) := by
  simp [parseGo, h]

/-- A nonzero length followed by that many bytes is a non-final chunk. -/
theorem parseGo_chunk {s rest : Bytes} {n : Nat} (h : readLength s = some (n, rest)) (hn : n ≠ 0)
    (hlen : n ≤ rest.length) (fuel : Nat) (acc : List Bytes) :
    parseGo (fuel + 1) acc s = parseGo fuel (rest.take n :: acc) (rest.drop n) := by
  simp [parseGo, h, hn, List.length_take, Nat.min_eq_left hlen]

/-- A nonzero length with fewer bytes after it is a truncated stream. -/
theorem parseGo_short {s rest : Bytes} {n : Nat} (h : readLength s = some (n, rest)) (hn : n ≠ 0)
    (hlen : rest.length < n) (fuel : Nat) (acc : List Bytes) :
    parseGo (fuel + 1) acc s = none := by
  simp [parseGo, h, hn, List.length_take]; omega

theorem readLength_encodeLength {n : Nat} (hn : n < 2 ^ 62) (rest : Bytes) :
    readLength (encodeLength n ++ rest) = some (n, rest) := by
  rw [readLength_eq]
  exact (readVarint_eq_some_iff _ _ _).2 ⟨_, fits_minimalTwoMsb hn, rfl⟩

theorem readLength_zero (s : Bytes) : readLength (0 :: s) = some (0, s) := by
  simp [readLength]

theorem parseGo_encodeStream {cs : List Bytes} (h : ChunksOk cs) (fin : Bytes) {fuel : Nat}
    (hf : cs.length < fuel) (acc : List Bytes) :
    parseGo fuel acc (encodeStream cs fin) = some (acc.reverse ++ cs, fin) := by
  induction cs generalizing fuel acc with
  | nil =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [encodeStream, encodeChunks, parseGo_zero (readLength_zero fin)]
  | cons c cs ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hc := h c (by simp)
    have hcs : ChunksOk cs := fun d hd => h d (by simp [hd])
    have hr := readLength_encodeLength hc.2 (c ++ encodeStream cs fin)
    have hs : encodeStream (c :: cs) fin = encodeLength c.length ++ (c ++ encodeStream cs fin) := by
      simp [encodeStream, encodeChunks, List.append_assoc]
    rw [hs, parseGo_chunk hr (by omega) (by simp) k acc, List.take_left' rfl,
      List.drop_left' rfl, ih hcs (by simp at hf; omega)]
    simp

/-- The encoding a sender writes reads back as its chunks. -/
theorem parse_encodeStream {cs : List Bytes} (h : ChunksOk cs) (fin : Bytes) :
    parse (encodeStream cs fin) = some (cs, fin) := by
  have hlen : cs.length < (encodeStream cs fin).length + 1 := by
    have : ∀ ds : List Bytes, ChunksOk ds → ds.length ≤ (encodeChunks ds).length := by
      intro ds hds
      induction ds with
      | nil => simp
      | cons d ds ih =>
        have hd := hds d (by simp)
        have := ih fun e he => hds e (by simp [he])
        simp only [encodeChunks, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
        omega
    have := this cs h
    simp only [encodeStream, List.length_append, List.length_cons]; omega
  unfold parse
  simpa using parseGo_encodeStream h fin hlen []

end ChunkedOhttp
