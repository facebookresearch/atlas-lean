/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Ack
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Model.Decode
import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Relation.Varint

/-!
# mvfst ACK decoding against RFC 9000 §19.3

`decodeAckFrame` equals the specification decoder followed by mvfst's ACK Delay
conversion: it accepts exactly the frames whose ranges §19.3.1 accepts, computes the
same ranges, and rejects everything else with FRAME_ENCODING_ERROR. The one extra
rejection is an ACK Delay whose scaled value overflows 63 bits.
-/

namespace Quic.Relation

attribute [local instance] Quic.Mvfst.decEqExcept

open Quic.Mvfst

/-- An acknowledged range `(smallest, largest)` as an `AckBlock`. -/
def toBlock (r : Int × Int) : AckBlock := ⟨UInt64.ofNat r.1.toNat, UInt64.ofNat r.2.toNat⟩

private theorem ofNat_toNat_of_lt {x : Nat} (h : x < 2 ^ 62) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat']; omega_nc

private theorem nextAckedPacketGap_eq (cur : UInt64) (gap : Nat) (hg : gap < 2 ^ 62) :
    nextAckedPacketGap cur (UInt64.ofNat gap) =
      if cur.toNat < gap + 2 then .error .FRAME_ENCODING_ERROR
      else .ok (UInt64.ofNat (cur.toNat - gap - 2)) := by
  have h2 : (UInt64.ofNat gap + 2).toNat = gap + 2 := by
    rw [UInt64.toNat_add, ofNat_toNat_of_lt hg]; simp only [UInt64.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]; omega_nc
  unfold nextAckedPacketGap
  simp only [UInt64.lt_iff_toNat_lt, h2]
  split
  · rfl
  · congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h2]; omega_nc), h2,
      UInt64.toNat_ofNat']
    have := cur.toNat_lt; omega_nc

private theorem nextAckedPacketLen_eq (cur : UInt64) (len : Nat) (hl : len < 2 ^ 62) :
    nextAckedPacketLen cur (UInt64.ofNat len) =
      if cur.toNat < len then .error .FRAME_ENCODING_ERROR
      else .ok (UInt64.ofNat (cur.toNat - len)) := by
  unfold nextAckedPacketLen
  simp only [UInt64.lt_iff_toNat_lt, ofNat_toNat_of_lt hl]
  split
  · rfl
  · congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ofNat_toNat_of_lt hl]; omega_nc),
      ofNat_toNat_of_lt hl, UInt64.toNat_ofNat']
    have := cur.toNat_lt; omega_nc

theorem decodeAckBlocks_eq (n : Nat) (cur : UInt64) (hcur : cur.toNat < 2 ^ 62)
    (cursor : List UInt8) :
    decodeAckBlocks n cur cursor =
      match Spec.readAckRanges n cursor with
      | none => .error .FRAME_ENCODING_ERROR
      | some (pairs, rest) =>
        match Spec.rangesFrom cur.toNat pairs with
        | none => .error .FRAME_ENCODING_ERROR
        | some rs => .ok (rs.map toBlock, rest) := by
  induction n generalizing cur cursor with
  | zero => rfl
  | succ n ih =>
    simp only [decodeAckBlocks, Spec.readAckRanges, decodeQuicInteger_eq_readVarint]
    rcases h1 : Spec.readVarint cursor with _ | ⟨gap, r1⟩
    · rfl
    rcases h2 : Spec.readVarint r1 with _ | ⟨len, r2⟩
    · simp [h2]
    have hg := Spec.readVarint_lt h1
    have hl := Spec.readVarint_lt h2
    simp only [Option.map_some, h2, Option.bind_eq_bind, Option.bind_some,
      nextAckedPacketGap_eq cur gap hg]
    by_cases hcg : cur.toNat < gap + 2
    · rw [ite_eq_left hcg]
      rcases h3 : Spec.readAckRanges n r2 with _ | ⟨ps, rest⟩
      · rfl
      · simp only [Option.bind_some, pure, Spec.rangesFrom]
        rw [ite_eq_left (by omega_nc)]
        try rfl
    rw [ite_eq_right hcg]
    simp only [bind, Except.bind, nextAckedPacketLen_eq _ len hl,
      ofNat_toNat_of_lt (show cur.toNat - gap - 2 < 2 ^ 62 by omega_nc)]
    by_cases hcl : cur.toNat - gap - 2 < len
    · rw [ite_eq_left hcl]
      rcases h3 : Spec.readAckRanges n r2 with _ | ⟨ps, rest⟩
      · rfl
      · simp only [Option.bind_some, pure, Spec.rangesFrom]
        rw [ite_eq_left (by omega_nc)]
        try rfl
    rw [ite_eq_right hcl]
    simp only []
    rw [ih _ (by rw [ofNat_toNat_of_lt (by omega_nc)]; omega_nc)]
    rcases h3 : Spec.readAckRanges n r2 with _ | ⟨ps, rest⟩
    · rfl
    simp only [Option.bind_some, pure, Spec.rangesFrom]
    rw [ite_eq_right (by omega_nc),
      ofNat_toNat_of_lt (show cur.toNat - gap - 2 - len < 2 ^ 62 by omega_nc)]
    have hsm : ((cur.toNat : Int) - gap - 2 - len) = ((cur.toNat - gap - 2 - len : Nat) : Int) := by
      omega_nc
    rw [hsm]
    rcases h4 : Spec.rangesFrom ((cur.toNat - gap - 2 - len : Nat) : Int) ps with _ | rs
    · rfl
    · simp only [Option.map_some, List.map_cons, toBlock, Int.toNat_natCast,
        show (cur.toNat : Int) - gap - 2 = ((cur.toNat - gap - 2 : Nat) : Int) by omega_nc]
      rfl

theorem convertEncodedDurationToMicroseconds_error (e : UInt8) (v : UInt64)
    (c : TransportErrorCode) (h : convertEncodedDurationToMicroseconds e v = .error c) :
    c = .FRAME_ENCODING_ERROR := by
  unfold convertEncodedDurationToMicroseconds at h
  simp only [] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

private theorem varint_len {b r : List UInt8} {v : Nat} (h : Spec.readVarint b = some (v, r)) :
    r.length + 1 ≤ b.length := by
  obtain ⟨k, -, rfl⟩ := (Spec.readVarint_eq_some_iff _ _ _).1 h
  rw [List.length_append, Spec.encodeVarint, Spec.length_bigEndian]
  have := Nat.one_le_two_pow (n := k); omega_nc

/-- mvfst's ACK decoder is the §19.3 decoder followed by mvfst's ACK Delay conversion and
1000 s clamp: it accepts exactly when the fields parse, §19.3.1 computes no negative
packet number, and the delay converts; it returns the §19.3.1 ranges; every rejection is
FRAME_ENCODING_ERROR. The `> remaining / 2` count check rejects only frames whose ranges
the rest of the packet cannot carry (§20.1). -/
theorem decodeAckFrame_eq_spec (cursor : List UInt8) (longHeader : Bool) (exp : UInt8) :
    decodeAckFrame cursor longHeader exp =
      match Spec.parseAckFrame cursor with
      | none => .error .FRAME_ENCODING_ERROR
      | some (f, rest) =>
        match Spec.ackFrameRanges f with
        | none => .error .FRAME_ENCODING_ERROR
        | some ranges =>
          (convertEncodedDurationToMicroseconds
              (if longHeader then kDefaultAckDelayExponent else exp)
              (UInt64.ofNat f.ackDelay)).map fun d =>
            (⟨UInt64.ofNat f.largestAcknowledged, if d > 1000 * 1000 * 1000 then 0 else d,
              ranges.map toBlock⟩, rest) := by
  unfold decodeAckFrame Spec.parseAckFrame
  simp only [decodeQuicInteger_eq_readVarint]
  rcases h1 : Spec.readVarint cursor with _ | ⟨largest, r1⟩
  · rfl
  rcases h2 : Spec.readVarint r1 with _ | ⟨delay, r2⟩
  · simp [h2]
  rcases h3 : Spec.readVarint r2 with _ | ⟨count, r3⟩
  · simp [h2, h3]
  have hL := Spec.readVarint_lt h1
  have hD := Spec.readVarint_lt h2
  have hC := Spec.readVarint_lt h3
  simp only [Option.map_some, h2, h3, Option.bind_eq_bind, Option.bind_some,
    ofNat_toNat_of_lt hC]
  rcases h4 : Spec.readVarint r3 with _ | ⟨first, r4⟩
  · split <;> rfl
  have hF := Spec.readVarint_lt h4
  have hr4 := varint_len h4
  simp only [Option.map_some, Option.bind_some]
  by_cases hcb : count > r3.length / 2
  · rw [ite_eq_left hcb]
    rcases h5 : Spec.readAckRanges count r4 with _ | ⟨ps, rest⟩
    · rfl
    · exfalso; have := Spec.readAckRanges_length _ _ _ _ h5; omega_nc
  rw [ite_eq_right hcb]
  simp only [nextAckedPacketLen_eq _ first hF, ofNat_toNat_of_lt hL]
  by_cases hlf : largest < first
  · rw [ite_eq_left hlf]
    rcases h5 : Spec.readAckRanges count r4 with _ | ⟨ps, rest⟩
    · rfl
    · simp only [Option.bind_some, pure, Spec.ackFrameRanges,
        show ((largest : Int) - first < 0) by omega_nc, ite_true]
      rfl
  rw [ite_eq_right hlf]
  simp only [bind, Except.bind]
  rw [decodeAckBlocks_eq count _ (by rw [ofNat_toNat_of_lt (by omega_nc)]; omega_nc) r4,
    ofNat_toNat_of_lt (show largest - first < 2 ^ 62 by omega_nc)]
  generalize hd : convertEncodedDurationToMicroseconds
    (if longHeader = true then kDefaultAckDelayExponent else exp) (UInt64.ofNat delay) = conv
  have hconv : ∀ c, conv = .error c → c = .FRAME_ENCODING_ERROR := fun c h =>
    convertEncodedDurationToMicroseconds_error _ _ _ (hd.trans h)
  rcases h5 : Spec.readAckRanges count r4 with _ | ⟨ps, rest⟩
  · rcases conv with c | d
    · simp [hconv c rfl]
    · rfl
  simp only [Option.bind_some, pure, Spec.ackFrameRanges,
    show ((largest : Int) - first) = ((largest - first : Nat) : Int) by omega_nc]
  rcases h6 : Spec.rangesFrom ((largest - first : Nat) : Int) ps with _ | rs
  · rcases conv with c | d
    · simp [hconv c rfl]
    · rfl
  · simp only [Option.map_some, show ¬(((largest - first : Nat) : Int) < 0) by omega_nc, ite_false]
    rcases conv with c | d
    · simp [hd, hconv c rfl, Except.map]
    · simp only [hd, Except.map, List.map_cons, toBlock, Int.toNat_natCast]
      rfl

/-- Every frame mvfst accepts parses under §19.3, and its blocks are the §19.3.1 ranges:
none underflows, all lie in `[0, Largest Acknowledged]`, the first ends at Largest
Acknowledged, and each later one sits at least two below the previous smallest. -/
theorem decodeAckFrame_ok (cursor rest : List UInt8) (longHeader : Bool) (exp : UInt8)
    (frame : ReadAckFrame) (h : decodeAckFrame cursor longHeader exp = .ok (frame, rest)) :
    ∃ f ranges, Spec.parseAckFrame cursor = some (f, rest) ∧
      Spec.ackFrameRanges f = some ranges ∧ frame.ackBlocks = ranges.map toBlock ∧
      frame.largestAcked = UInt64.ofNat f.largestAcknowledged ∧ f.largestAcknowledged < 2 ^ 62 ∧
      Spec.Descending f.largestAcknowledged ranges := by
  rw [decodeAckFrame_eq_spec] at h
  rcases hp : Spec.parseAckFrame cursor with _ | ⟨f, rest'⟩
  · simp [hp] at h
  rcases hr : Spec.ackFrameRanges f with _ | ranges
  · simp [hp, hr] at h
  simp only [hp, hr] at h
  rcases hc : convertEncodedDurationToMicroseconds
    (if longHeader = true then kDefaultAckDelayExponent else exp) (UInt64.ofNat f.ackDelay) with
    c | d
  · simp [hc, Except.map] at h
  simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlt : f.largestAcknowledged < 2 ^ 62 := by
    obtain ⟨r, h1⟩ := Spec.parseAckFrame_largest hp
    exact Spec.readVarint_lt h1
  exact ⟨f, ranges, rfl, hr, rfl, rfl, hlt, Spec.ackFrameRanges_descending f ranges hr⟩

private theorem map_error {α β ε : Type} {f : α → β} {e : Except ε α} {c : ε}
    (h : Except.map f e = .error c) : e = .error c := by
  cases e <;> simp [Except.map] at h ⊢; exact h

/-- mvfst rejects ACK frames only with FRAME_ENCODING_ERROR. -/
theorem decodeAckFrame_error (cursor : List UInt8) (longHeader : Bool) (exp : UInt8)
    (c : TransportErrorCode) (h : decodeAckFrame cursor longHeader exp = .error c) :
    c = .FRAME_ENCODING_ERROR := by
  rw [decodeAckFrame_eq_spec] at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · exact convertEncodedDurationToMicroseconds_error _ _ _ (map_error h)

/-- The divergence: Largest Acknowledged 5, ACK Delay 2^61 (an 8-byte varint), no further
ranges. §19.3 accepts the frame and acknowledges packet 5; mvfst rejects it because
`2^61 · 2^3` overflows the 63-bit microsecond count (Decode.cpp:161-172). -/
theorem decodeAckFrame_delay_overflow :
    Spec.parseAckFrame [5, 0xE0, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
      some (⟨5, 2 ^ 61, 0, []⟩, []) ∧
    Spec.ackFrameRanges ⟨5, 2 ^ 61, 0, []⟩ = some [(5, 5)] ∧
    decodeAckFrame [5, 0xE0, 0, 0, 0, 0, 0, 0, 0, 0, 0] false 3 =
      .error .FRAME_ENCODING_ERROR := by
  decide

end Quic.Relation
