/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Spec.Frames
import FormalizedPapers.ComputerScience.IETF.RFC1813Nfs3.Prelude
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Model.Decode
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicWire.Relation.Varint

/-!
# mvfst frame decoders against RFC 9000 §19

`Agrees m v`: both accept with the same frame (fields compared as numbers) and the same
rest of the payload, or both reject and mvfst's code is one the frame clause names (§11's
generic substitutes are not counted). The
RESET_STREAM, MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS decoders agree on every payload;
the CRYPTO, NEW_TOKEN, STREAM, STREAMS_BLOCKED and NEW_CONNECTION_ID decoders agree
except on the inputs their `_agrees_or` theorems name; the CONNECTION_CLOSE decoders
agree under the three conditions of their `_agrees_of` theorems, whose failures the
tests witness.
-/

namespace Quic.Relation

open Quic.Mvfst Quic.Spec

/-- A decoded frame as the §19 fields it carries. -/
def _root_.Quic.Mvfst.ReadFrame.toSpec : ReadFrame → Spec.Frame
  | .rstStream s e f _ => .resetStream s.toNat e.toNat f.toNat
  | .readCrypto o d => .crypto o.toNat d
  | .readNewToken t => .newToken t
  | .readStream s o d f => .stream s.toNat o.toNat d f
  | .maxData m => .maxData m.toNat
  | .maxStreamData s m => .maxStreamData s.toNat m.toNat
  | .maxStreams n b => .maxStreams b n.toNat
  | .streamsBlocked n b => .streamsBlocked b n.toNat
  | .newConnectionId s r c t => .newConnectionId s.toNat r.toNat c t
  | .connectionClose e t r => .connectionClose e.toNat (t.map UInt64.toNat) r

/-- mvfst's decoder result agrees with the RFC verdict. -/
def Agrees : Decoded → Verdict → Prop
  | .ok (f, r), .ok g r' => f.toSpec = g ∧ r = r'
  | .error e, .error allowed => e ∈ allowed
  | _, _ => False

/-- `QUIC_TRY_DECODE_INT` is `readVarint` with FRAME_ENCODING_ERROR on failure. -/
theorem decodeInt_eq (c : List UInt8) :
    decodeInt c = match readVarint c with
      | none => .error .FRAME_ENCODING_ERROR
      | some (v, r) => .ok (UInt64.ofNat v, r) := by
  unfold decodeInt
  rw [decodeQuicInteger_eq_readVarint]
  cases readVarint c <;> rfl

/-- Closes a leaf of a field-by-field case split. -/
scoped macro (name := agreeLeaf) "agree_leaf" : tactic => `(tactic|
  (simp_all [Agrees, badlyFormatted, Mvfst.ReadFrame.toSpec, EdenNfs.split?, ← Nat.not_lt] <;> omega_nc))

/-- RESET_STREAM (Figure 28): mvfst agrees on every payload. -/
theorem decodeRstStreamFrame_agrees (c : List UInt8) :
    Agrees (decodeRstStreamFrame false c) (parseResetStream c) := by
  unfold decodeRstStreamFrame parseResetStream
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => agree_leaf
  | some p1 =>
    obtain ⟨a, c1⟩ := p1
    cases h2 : readVarint c1 with
    | none => agree_leaf
    | some p2 =>
      obtain ⟨b, c2⟩ := p2
      cases h3 : readVarint c2 with
      | none => agree_leaf
      | some p3 =>
        have := readVarint_lt h1; have := readVarint_lt h2; have := readVarint_lt h3
        agree_leaf

/-- RESET_STREAM (`reliable = false`) never carries a Reliable Size. -/
theorem decodeRstStreamFrame_false_reliableSize {c rest : List UInt8} {s e f : UInt64}
    {r : Option UInt64} (h : decodeRstStreamFrame false c = .ok (.rstStream s e f r, rest)) :
    r = none := by
  unfold decodeRstStreamFrame at h
  cases h1 : decodeInt c with
  | error _ => simp [h1] at h
  | ok p1 =>
    obtain ⟨a, c1⟩ := p1
    cases h2 : decodeInt c1 with
    | error _ => simp [h1, h2] at h
    | ok p2 =>
      obtain ⟨b, c2⟩ := p2
      cases h3 : decodeInt c2 with
      | error _ => simp [h1, h2, h3] at h
      | ok p3 =>
        obtain ⟨d, c3⟩ := p3
        simp [h1, h2, h3] at h
        exact h.1.2.2.2.symm

theorem toNat_of_readVarint {c r : List UInt8} {v : Nat}
    (h : readVarint c = some (v, r)) : (UInt64.ofNat v).toNat = v ∧ v < 2 ^ 62 :=
  ⟨toNat_ofNat_of_readVarint h, readVarint_lt h⟩

/-- MAX_DATA (Figure 33). -/
theorem decodeMaxDataFrame_agrees (c : List UInt8) :
    Agrees (decodeMaxDataFrame c) (parseMaxData c) := by
  unfold decodeMaxDataFrame parseMaxData
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => agree_leaf
  | some p1 => obtain ⟨a, c1⟩ := p1; have := readVarint_lt h1; agree_leaf

/-- MAX_STREAM_DATA (Figure 34). -/
theorem decodeMaxStreamDataFrame_agrees (c : List UInt8) :
    Agrees (decodeMaxStreamDataFrame c) (parseMaxStreamData c) := by
  unfold decodeMaxStreamDataFrame parseMaxStreamData
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => agree_leaf
  | some p1 =>
    obtain ⟨a, c1⟩ := p1
    cases h2 : readVarint c1 with
    | none => agree_leaf
    | some p2 =>
      obtain ⟨b, c2⟩ := p2
      have := readVarint_lt h1; have := readVarint_lt h2; agree_leaf

theorem kMaxMaxStreams_toNat : kMaxMaxStreams.toNat = maxStreamsLimit := rfl

/-- MAX_STREAMS (Figure 35, §19.11): mvfst rejects exactly the counts above 2^60, with
FRAME_ENCODING_ERROR. -/
theorem decodeMaxStreamsFrame_agrees (bidi : Bool) (c : List UInt8) :
    Agrees (decodeMaxStreamsFrame bidi c) (parseMaxStreams bidi c) := by
  unfold decodeMaxStreamsFrame parseMaxStreams
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => agree_leaf
  | some p1 =>
    obtain ⟨n, c1⟩ := p1
    obtain ⟨hn, hlt⟩ := toNat_of_readVarint h1
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, hn, kMaxMaxStreams_toNat]
    split <;> agree_leaf

/-- STREAMS_BLOCKED (Figure 38): mvfst agrees, except that it accepts a Maximum Streams
value above 2^60, which §19.14 requires rejecting. -/
theorem decodeStreamsBlockedFrame_agrees_or (bidi : Bool) (c : List UInt8) :
    Agrees (decodeStreamsBlockedFrame bidi c) (parseStreamsBlocked bidi c) ∨
      ∃ n r, decodeStreamsBlockedFrame bidi c = .ok (.streamsBlocked n bidi, r) ∧
        n.toNat > maxStreamsLimit ∧
        parseStreamsBlocked bidi c = .error [.STREAM_LIMIT_ERROR, .FRAME_ENCODING_ERROR] := by
  unfold decodeStreamsBlockedFrame parseStreamsBlocked
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => left; agree_leaf
  | some p1 =>
    obtain ⟨n, c1⟩ := p1
    obtain ⟨hn, hlt⟩ := toNat_of_readVarint h1
    by_cases hc : n > maxStreamsLimit
    · right; exact ⟨UInt64.ofNat n, c1, rfl, by rw [hn]; exact hc, by simp [hc]⟩
    · left; simp only [hc, ite_false]; agree_leaf

/-- NEW_TOKEN (Figure 31): mvfst agrees, except that it accepts an empty Token, which
§19.7 requires a client to reject with FRAME_ENCODING_ERROR. -/
theorem decodeNewTokenFrame_agrees_or (c : List UInt8) :
    Agrees (decodeNewTokenFrame c) (parseNewToken c) ∨
      ∃ r, decodeNewTokenFrame c = .ok (.readNewToken [], r) ∧
        parseNewToken c = .error [.FRAME_ENCODING_ERROR] := by
  unfold decodeNewTokenFrame parseNewToken
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => left; agree_leaf
  | some p1 =>
    obtain ⟨n, c1⟩ := p1
    obtain ⟨hn, hlt⟩ := toNat_of_readVarint h1
    simp only [hn]
    by_cases hshort : c1.length < n
    · left
      have : EdenNfs.split? n c1 = none := EdenNfs.split?_none.2 hshort
      simp only [hshort, ite_true, this]; agree_leaf
    · have ht : EdenNfs.split? n c1 = some (c1.take n, c1.drop n) := split?_eq_some_iff.2 ⟨by omega_nc, rfl, rfl⟩
      simp only [hshort, ite_false, ht]
      by_cases h0 : n = 0
      · right; subst h0; exact ⟨c1.drop 0, by simp, by simp [badlyFormatted]⟩
      · left; simp only [h0, ite_false]; agree_leaf

/-- CRYPTO (Figure 30): mvfst agrees, except that its decoder accepts Offset plus
Length above 2^62 - 1, which §19.6 requires rejecting (the receive path then applies
its crypto buffer limit, `cryptoBufferCheck_bound`). -/
theorem decodeCryptoFrame_agrees_or (c : List UInt8) :
    Agrees (decodeCryptoFrame c) (parseCrypto c) ∨
      ∃ o d r, decodeCryptoFrame c = .ok (.readCrypto o d, r) ∧
        o.toNat + d.length > maxStreamOffset ∧
        parseCrypto c = .error [.FRAME_ENCODING_ERROR, .CRYPTO_BUFFER_EXCEEDED] := by
  unfold decodeCryptoFrame parseCrypto
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => left; agree_leaf
  | some p1 =>
    obtain ⟨o, c1⟩ := p1
    obtain ⟨ho, hol⟩ := toNat_of_readVarint h1
    simp only []
    cases h2 : readVarint c1 with
    | none => left; agree_leaf
    | some p2 =>
      obtain ⟨n, c2⟩ := p2
      obtain ⟨hn, hnl⟩ := toNat_of_readVarint h2
      simp only [hn]
      by_cases hshort : c2.length < n
      · left
        have : EdenNfs.split? n c2 = none := EdenNfs.split?_none.2 hshort
        simp only [hshort, ite_true, this]; agree_leaf
      · have ht : EdenNfs.split? n c2 = some (c2.take n, c2.drop n) := split?_eq_some_iff.2 ⟨by omega_nc, rfl, rfl⟩
        have hlen : (c2.take n).length = n := List.length_take_of_le (by omega_nc)
        simp only [hshort, ite_false, ht]
        by_cases hb : o + n > maxStreamOffset
        · right
          refine ⟨UInt64.ofNat o, c2.take n, c2.drop n, rfl, ?_, by simp [hb]⟩
          rw [ho, hlen]; exact hb
        · left; simp only [hb, ite_false]; agree_leaf

theorem stream_bits : ∀ t : Fin 8,
    (UInt8.ofNat (8 + t.val) &&& 0x04 = 0 ↔ (8 + t.val) &&& 0x04 = 0) ∧
    (UInt8.ofNat (8 + t.val) &&& 0x02 = 0 ↔ (8 + t.val) &&& 0x02 = 0) ∧
    (UInt8.ofNat (8 + t.val) &&& 0x01 ≠ 0 ↔ (8 + t.val) &&& 0x01 ≠ 0) := by
  decide

theorem streamOffset_eq (t : Fin 8) (c : List UInt8) :
    Mvfst.streamOffset (UInt8.ofNat (8 + t.val)) c =
      (Spec.streamOffset (8 + t.val) c).map fun r => (UInt64.ofNat r.1, r.2) := by
  unfold Mvfst.streamOffset Spec.streamOffset
  by_cases h : (8 + t.val) &&& 0x04 = 0
  · simp only [(stream_bits t).1.2 h, h, ite_true, Option.map_some]; rfl
  · simp only [mt (stream_bits t).1.1 h, h, ite_false, decodeQuicInteger_eq_readVarint,
      Option.map_map]
    rfl

theorem streamOffset_lt {type : Nat} {c r : List UInt8} {o : Nat}
    (h : Spec.streamOffset type c = some (o, r)) : o < 2 ^ 62 := by
  unfold Spec.streamOffset at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega_nc
  · exact readVarint_lt h

/-- STREAM (Figure 32) for each of the eight frame types: mvfst agrees, except that its
decoder accepts Offset plus data length above 2^62 - 1, which §19.8 requires rejecting
(on an Open receive side stream flow control rejects them later, `streamData_bound`; F7a). -/
theorem decodeStreamFrame_agrees_or (t : Fin 8) (c : List UInt8) :
    Agrees (decodeStreamFrame (UInt8.ofNat (8 + t.val)) c) (parseStream (8 + t.val) c) ∨
      ∃ s o d f r, decodeStreamFrame (UInt8.ofNat (8 + t.val)) c = .ok (.readStream s o d f, r) ∧
        o.toNat + d.length > maxStreamOffset ∧
        parseStream (8 + t.val) c = .error [.FRAME_ENCODING_ERROR, .FLOW_CONTROL_ERROR] := by
  obtain ⟨-, hlenb, hfinb⟩ := stream_bits t
  have hfin : decide (UInt8.ofNat (8 + t.val) &&& 0x01 ≠ 0) = decide ((8 + t.val) &&& 0x01 ≠ 0) :=
    decide_eq_decide.2 hfinb
  unfold decodeStreamFrame parseStream
  rw [decodeQuicInteger_eq_readVarint]
  cases h1 : readVarint c with
  | none => left; agree_leaf
  | some p1 =>
    obtain ⟨sid, c1⟩ := p1
    obtain ⟨hs, hsl⟩ := toNat_of_readVarint h1
    simp only [Option.map_some]
    rw [streamOffset_eq]
    cases h2 : Spec.streamOffset (8 + t.val) c1 with
    | none => left; agree_leaf
    | some p2 =>
      obtain ⟨o, c2⟩ := p2
      have hol := streamOffset_lt h2
      have ho : (UInt64.ofNat o).toNat = o := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega_nc)
      simp only [Option.map_some]
      unfold Spec.streamData
      by_cases hl : (8 + t.val) &&& 0x02 = 0
      · simp only [hlenb.2 hl, hl, ite_true, hfin]
        by_cases hb : o + c2.length > maxStreamOffset
        · right
          exact ⟨_, _, _, _, _, rfl, by rw [ho]; exact hb, by simp [hb]⟩
        · left; simp only [hb, ite_false]; agree_leaf
      · simp only [mt hlenb.1 hl, hl, ite_false, hfin]
        rw [decodeQuicInteger_eq_readVarint]
        cases h3 : readVarint c2 with
        | none => left; agree_leaf
        | some p3 =>
          obtain ⟨n, c3⟩ := p3
          obtain ⟨hn, hnl⟩ := toNat_of_readVarint h3
          simp only [Option.map_some, hn]
          by_cases hshort : c3.length < n
          · left
            have : EdenNfs.split? n c3 = none := EdenNfs.split?_none.2 hshort
            simp only [hshort, ite_true, this]; agree_leaf
          · have ht : EdenNfs.split? n c3 = some (c3.take n, c3.drop n) := split?_eq_some_iff.2 ⟨by omega_nc, rfl, rfl⟩
            have hlen : (c3.take n).length = n := List.length_take_of_le (by omega_nc)
            simp only [hshort, ite_false, ht, hlen]
            by_cases hb : o + n > maxStreamOffset
            · right
              exact ⟨_, _, _, _, _, rfl, by rw [ho, hlen]; exact hb, by simp [hb]⟩
            · left; simp only [hb, ite_false]; agree_leaf

private theorem uint8_eq_zero_iff (b : UInt8) : b = 0 ↔ b.toNat = 0 := by
  rw [← UInt8.toNat_inj]; rfl

/-- NEW_CONNECTION_ID (Figure 39): mvfst agrees, except that its decoder accepts Retire
Prior To above Sequence Number, which §19.15 requires rejecting with
FRAME_ENCODING_ERROR (mvfst rejects it later with PROTOCOL_VIOLATION,
`newConnectionId_retirePriorTo_code`). -/
theorem decodeNewConnectionIdFrame_agrees_or (c : List UInt8) :
    Agrees (decodeNewConnectionIdFrame c) (parseNewConnectionId c) ∨
      ∃ s rp cid tok r, decodeNewConnectionIdFrame c = .ok (.newConnectionId s rp cid tok, r) ∧
        rp.toNat > s.toNat ∧ parseNewConnectionId c = .error [.FRAME_ENCODING_ERROR] := by
  unfold decodeNewConnectionIdFrame parseNewConnectionId
  simp only [decodeInt_eq]
  cases h1 : readVarint c with
  | none => left; agree_leaf
  | some p1 =>
    obtain ⟨sq, c1⟩ := p1
    obtain ⟨hs, hsl⟩ := toNat_of_readVarint h1
    simp only []
    cases h2 : readVarint c1 with
    | none => left; agree_leaf
    | some p2 =>
      obtain ⟨rp, c2⟩ := p2
      obtain ⟨hr, hrl⟩ := toNat_of_readVarint h2
      simp only []
      cases c2 with
      | nil => left; agree_leaf
      | cons len c3 =>
        simp only [uint8_eq_zero_iff, kMaxConnectionIdSize]
        have hlen := len.toNat_lt
        have hle : len.toNat ≤ c3.length ↔ ¬ c3.length < len.toNat := by omega_nc
        by_cases hl : len.toNat < 1 ∨ len.toNat > 20
        · left
          by_cases hshort : c3.length < len.toNat
          · agree_leaf
          · have : len.toNat = 0 ∨ len.toNat > 20 := by omega_nc
            agree_leaf
        · have hl' : ¬(len.toNat = 0 ∨ len.toNat > 20) := by omega_nc
          by_cases hshort : c3.length < len.toNat
          · left; agree_leaf
          · by_cases h16 : (c3.drop len.toNat).length < 16
            · left
              simp only [EdenNfs.split?, hl, hl', show len.toNat ≤ c3.length by omega, h16, ite_true, ite_false]
              agree_leaf
            · by_cases hrs : rp > sq
              · right
                refine ⟨UInt64.ofNat sq, UInt64.ofNat rp, c3.take len.toNat,
                  (c3.drop len.toNat).take 16, (c3.drop len.toNat).drop 16, ?_, ?_, ?_⟩
                · simp only [hshort, hl', h16, ite_false]
                · rw [hs, hr]; exact hrs
                · simp only [EdenNfs.split?, hl, show len.toNat ≤ c3.length by omega, show 16 ≤ (c3.drop len.toNat).length by omega, h16, hrs, ite_true, ite_false, badlyFormatted]
              · left
                simp only [EdenNfs.split?, hl, hl', show len.toNat ≤ c3.length by omega, show 16 ≤ (c3.drop len.toNat).length by omega, h16, hrs, ite_true, ite_false]
                agree_leaf

/-- The NEW_CONNECTION_ID frames the decoder lets through with Retire Prior To above
Sequence Number close the connection with PROTOCOL_VIOLATION, not the FRAME_ENCODING_ERROR
§19.15 names; §11 allows that generic code in its place. -/
theorem newConnectionId_retirePriorTo_code {s rp : UInt64} (h : rp.toNat > s.toNat) :
    checkNewConnectionIdRetirePriorTo s rp = .error .PROTOCOL_VIOLATION ∧
      Code.PROTOCOL_VIOLATION ∉ [Code.FRAME_ENCODING_ERROR] := by
  refine ⟨?_, by decide⟩
  unfold checkNewConnectionIdRetirePriorTo
  rw [ite_eq_left (by rw [GT.gt, UInt64.lt_iff_toNat_lt]; exact h)]

/-- The reason phrase field of both close decoders agrees with the RFC's when its
declared length is at most 1024 and present in full. -/
theorem decodeReasonPhrase_eq {c c' : List UInt8} {len : Nat}
    (h : readVarint c = some (len, c')) (hlen : len ≤ 1024) (hfit : len ≤ c'.length) :
    decodeReasonPhrase c = .ok (c'.take len, c'.drop len) := by
  obtain ⟨hn, -⟩ := toNat_of_readVarint h
  unfold decodeReasonPhrase
  simp only [decodeInt_eq, h, hn]
  have : ¬(UInt64.ofNat len > kMaxReasonPhraseLength) := by
    simp only [GT.gt, UInt64.lt_iff_toNat_lt, hn]
    exact Nat.not_lt.2 hlen
  simp only [this, ite_false, Nat.min_eq_right hfit]

/-- CONNECTION_CLOSE type 0x1c (Figure 43): mvfst agrees whenever the Frame Type field is
one byte and the Reason Phrase is at most 1024 bytes and present in full. -/
theorem decodeConnectionCloseFrame_agrees_of (c : List UInt8)
    (h : ∀ e c1, readVarint c = some (e, c1) → ∀ t c2, readVarint c1 = some (t, c2) →
      c1.length = c2.length + 1 ∧
        ∀ len c3, readVarint c2 = some (len, c3) → len ≤ 1024 ∧ len ≤ c3.length) :
    Agrees (decodeConnectionCloseFrame c) (parseConnectionClose true c) := by
  unfold decodeConnectionCloseFrame parseConnectionClose closeFrameType
  simp only [decodeInt_eq, ite_true]
  cases h1 : readVarint c with
  | none => agree_leaf
  | some p1 =>
    obtain ⟨e, c1⟩ := p1
    obtain ⟨he, hel⟩ := toNat_of_readVarint h1
    simp only []
    rw [decodeQuicInteger_eq_readVarint]
    cases h2 : readVarint c1 with
    | none => agree_leaf
    | some p2 =>
      obtain ⟨t, c2⟩ := p2
      obtain ⟨ht, htl⟩ := toNat_of_readVarint h2
      obtain ⟨h1b, hrest⟩ := h e c1 h1 t c2 h2
      have hn : c1.length - c2.length = 1 := by omega_nc
      simp only [Option.map_some, hn, ne_eq, not_true_eq_false, ite_false]
      cases h3 : readVarint c2 with
      | none =>
        have : decodeReasonPhrase c2 = .error .FRAME_ENCODING_ERROR := by
          unfold decodeReasonPhrase; simp [decodeInt_eq, h3]
        simp only [this]; agree_leaf
      | some p3 =>
        obtain ⟨len, c3⟩ := p3
        obtain ⟨hlen, hfit⟩ := hrest len c3 h3
        have hfit' : ¬c3.length < len := by omega_nc
        simp only [decodeReasonPhrase_eq h3 hlen hfit, EdenNfs.split?, show len ≤ c3.length by omega, ite_true]
        agree_leaf

/-- CONNECTION_CLOSE type 0x1d (Figure 43): mvfst agrees whenever the Reason Phrase is
at most 1024 bytes and present in full. -/
theorem decodeApplicationClose_agrees_of (c : List UInt8)
    (h : ∀ e c1, readVarint c = some (e, c1) →
      ∀ len c2, readVarint c1 = some (len, c2) → len ≤ 1024 ∧ len ≤ c2.length) :
    Agrees (decodeApplicationClose c) (parseConnectionClose false c) := by
  unfold decodeApplicationClose parseConnectionClose closeFrameType
  simp only [decodeInt_eq, Bool.false_eq_true, ite_false]
  cases h1 : readVarint c with
  | none => agree_leaf
  | some p1 =>
    obtain ⟨e, c1⟩ := p1
    obtain ⟨he, hel⟩ := toNat_of_readVarint h1
    simp only []
    cases h2 : readVarint c1 with
    | none =>
      have : decodeReasonPhrase c1 = .error .FRAME_ENCODING_ERROR := by
        unfold decodeReasonPhrase; simp [decodeInt_eq, h2]
      simp only [this]; agree_leaf
    | some p2 =>
      obtain ⟨len, c2⟩ := p2
      obtain ⟨hlen, hfit⟩ := h e c1 h1 len c2 h2
      have hfit' : ¬c2.length < len := by omega_nc
      simp only [decodeReasonPhrase_eq h2 hlen hfit, EdenNfs.split?, show len ≤ c2.length by omega, ite_true]
      agree_leaf

end Quic.Relation
