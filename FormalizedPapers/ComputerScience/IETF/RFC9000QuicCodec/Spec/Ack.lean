/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9000QuicCodec.Spec.Varint

/-!
# RFC 9000 §19.3: ACK frames and ACK ranges

Frame type 0x02, fields after the type byte (Figure 25). ECN Counts (type 0x03) are
out of scope.
-/

namespace Quic.Spec

/-- Figure 25 fields; `ackRanges` holds the (Gap, ACK Range Length) pairs of Figure 26. -/
structure AckFrame where
  /-- Largest Acknowledged: the largest packet number being acknowledged. -/
  largestAcknowledged : Nat
  /-- ACK Delay as encoded; decoding multiplies it by 2^ack_delay_exponent (§13.2.5). -/
  ackDelay : Nat
  /-- First ACK Range: how many contiguous packets before `largestAcknowledged` are also
  acknowledged. -/
  firstAckRange : Nat
  /-- The (Gap, ACK Range Length) pairs, in frame order. -/
  ackRanges : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- `count` ACK Ranges: one Gap and one ACK Range Length per count (§19.3.1). -/
def readAckRanges : Nat → List UInt8 → Option (List (Nat × Nat) × List UInt8)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes => do
    let (gap, r1) ← readVarint bytes
    let (ackRange, r2) ← readVarint r1
    let (rest, r3) ← readAckRanges n r2
    pure ((gap, ackRange) :: rest, r3)

/-- Figure 25 without ECN Counts. `none`: a field is missing, so the frame is badly
formatted (FRAME_ENCODING_ERROR, §20.1). -/
def parseAckFrame (bytes : List UInt8) : Option (AckFrame × List UInt8) := do
  let (largest, r1) ← readVarint bytes
  let (delay, r2) ← readVarint r1
  let (count, r3) ← readVarint r2
  let (first, r4) ← readVarint r3
  let (ranges, r5) ← readAckRanges count r4
  pure (⟨largest, delay, first, ranges⟩, r5)

/-- §19.3.1 for the ranges after the first: `largest = previous_smallest - gap - 2`,
`smallest = largest - ack_range`; ranges are `(smallest, largest)`. -/
def rangesFrom (previousSmallest : Int) : List (Nat × Nat) → Option (List (Int × Int))
  | [] => some []
  | (gap, ackRange) :: rest =>
    let largest := previousSmallest - gap - 2
    let smallest := largest - ackRange
    if largest < 0 ∨ smallest < 0 then none
    else (rangesFrom smallest rest).map ((smallest, largest) :: ·)

/-- §19.3 and §19.3.1: the acknowledged ranges, highest first. `none`: a computed packet
number is negative, which MUST be a FRAME_ENCODING_ERROR. -/
def ackFrameRanges (f : AckFrame) : Option (List (Int × Int)) :=
  let smallest : Int := f.largestAcknowledged - f.firstAckRange
  if smallest < 0 then none
  else (rangesFrom smallest f.ackRanges).map ((smallest, f.largestAcknowledged) :: ·)

/-- Ranges below `bound`, each `0 ≤ smallest ≤ largest`, and each at least two below the
previous smallest, so a gap of at least one unacknowledged packet separates them. -/
def Descending : Int → List (Int × Int) → Prop
  | _, [] => True
  | bound, (s, l) :: rest => 0 ≤ s ∧ s ≤ l ∧ l ≤ bound ∧ Descending (s - 2) rest

theorem rangesFrom_descending (prev : Int) (pairs : List (Nat × Nat)) (rs : List (Int × Int))
    (h : rangesFrom prev pairs = some rs) : Descending (prev - 2) rs := by
  induction pairs generalizing prev rs with
  | nil => cases h; trivial
  | cons p pairs ih =>
    obtain ⟨gap, len⟩ := p
    simp only [rangesFrom] at h
    split at h
    · contradiction
    · rename_i hneg
      obtain ⟨rs', hrs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨by omega_nc, by omega_nc, by omega_nc, ih _ _ hrs⟩

/-- Every range an accepted frame acknowledges lies in `[0, Largest Acknowledged]`; the
first ends at Largest Acknowledged and the rest descend with gaps. -/
theorem ackFrameRanges_descending (f : AckFrame) (rs : List (Int × Int))
    (h : ackFrameRanges f = some rs) : Descending f.largestAcknowledged rs := by
  simp only [ackFrameRanges] at h
  split at h
  · contradiction
  · obtain ⟨rs', hrs, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by omega_nc, by omega_nc, Int.le_refl _, rangesFrom_descending _ _ _ hrs⟩

theorem parseAckFrame_largest {bytes rest : List UInt8} {f : AckFrame}
    (h : parseAckFrame bytes = some (f, rest)) :
    ∃ r, readVarint bytes = some (f.largestAcknowledged, r) := by
  unfold parseAckFrame at h
  rcases h1 : readVarint bytes with _ | ⟨l, r1⟩
  · simp [h1] at h
  · refine ⟨r1, ?_⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h
    rw [← he]

/-- Each ACK Range takes at least two bytes. -/
theorem readAckRanges_length (n : Nat) (bytes rest : List UInt8) (ps : List (Nat × Nat))
    (h : readAckRanges n bytes = some (ps, rest)) : 2 * n + rest.length ≤ bytes.length := by
  induction n generalizing bytes ps with
  | zero => cases h; simp
  | succ n ih =>
    simp only [readAckRanges, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨gap, r1⟩, h1, ⟨len, r2⟩, h2, ⟨ps', r3⟩, h3, he⟩ := h
    cases he
    dsimp only at h2 h3 ⊢
    have l1 : ∀ {b r : List UInt8} {v : Nat}, readVarint b = some (v, r) →
        r.length + 1 ≤ b.length :=
      fun hb => by
        obtain ⟨k, -, rfl⟩ := (readVarint_eq_some_iff _ _ _).1 hb
        rw [List.length_append, encodeVarint, length_bigEndian]
        have := Nat.one_le_two_pow (n := k); omega_nc
    have := l1 h1; have := l1 h2; have := ih _ _ h3
    dsimp only at *
    omega_nc

end Quic.Spec
