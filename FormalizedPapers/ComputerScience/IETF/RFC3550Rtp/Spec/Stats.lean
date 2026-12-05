/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3550Rtp.Prelude

/-!
# Reception statistics (RFC 3550 Appendix A.1, A.3, A.8)

`updateSeq` is the Appendix A.1 `update_seq` routine with its three parameters, in the C
semantics of the printed code (`udelta` is a `u_int16`, `seq == s->max_seq + 1` and
`seq < s->max_seq` compare in `int`, and the `u_int32` counters `cycles` and `received` wrap
modulo 2^32). `fractionLost` is the Appendix A.3 computation and `jitterStep` the
scaled-integer estimator of Appendix A.8.
-/

namespace Rtp.Spec

/-- `RTP_SEQ_MOD`. -/
def seqMod : Nat := 65536

/-- The `struct source` fields `update_seq` reads and writes. -/
structure SeqState where
  /-- `u_int16`. -/
  maxSeq : Nat
  /-- `u_int32`: shifted count of sequence number cycles. -/
  cycles : Nat
  /-- `base_seq`: base sequence number. -/
  baseSeq : Nat
  /-- `bad_seq`: last "bad" sequence number + 1. -/
  badSeq : Nat
  /-- `probation`: sequential packets still needed before the source is valid. -/
  probation : Nat
  /-- `received` (`u_int32`): packets received, modulo 2^32. -/
  received : Nat
  deriving DecidableEq, Repr

/-- `init_seq` (`received_prior` and `expected_prior` are not modeled). -/
def initSeq (s : SeqState) (seq : Nat) : SeqState :=
  { s with baseSeq := seq, maxSeq := seq, badSeq := seqMod + 1, cycles := 0, received := 0 }

/-- A new source: `init_seq(s, seq); s->max_seq = seq - 1; s->probation = MIN_SEQUENTIAL`. -/
def newSource (minSequential seq : Nat) : SeqState :=
  let s := initSeq ⟨0, 0, 0, 0, 0, 0⟩ seq
  { s with maxSeq := (seq + seqMod - 1) % seqMod, probation := minSequential }

/-- `update_seq`: the new state and whether the packet is valid (returns 1). A.1 gives 3000,
100 and 2 as typical values of `MAX_DROPOUT`, `MAX_MISORDER` and `MIN_SEQUENTIAL`. The
arguments are C values: `seq` a `u_int16`, the fields within their C types, and `int` limits
with `MIN_SEQUENTIAL ≥ 1` and `MAX_MISORDER ≤ RTP_SEQ_MOD`, so that the printed expressions
`MIN_SEQUENTIAL - 1` and `RTP_SEQ_MOD - MAX_MISORDER` are not negative. -/
def updateSeq (maxDropout maxMisorder minSequential : Nat) (s : SeqState) (seq : Nat) :
    SeqState × Bool :=
  let udelta := (seq + seqMod - s.maxSeq) % seqMod
  if s.probation ≠ 0 then
    if seq = s.maxSeq + 1 then
      if s.probation - 1 = 0 then
        let s1 := initSeq { s with probation := 0, maxSeq := seq } seq
        ({ s1 with received := (s1.received + 1) % 2 ^ 32 }, true)
      else ({ s with probation := s.probation - 1, maxSeq := seq }, false)
    else ({ s with probation := minSequential - 1, maxSeq := seq }, false)
  else if udelta < maxDropout then
    ({ s with cycles := if seq < s.maxSeq then (s.cycles + seqMod) % 2 ^ 32 else s.cycles,
              maxSeq := seq, received := (s.received + 1) % 2 ^ 32 }, true)
  else if udelta ≤ seqMod - maxMisorder then
    if seq = s.badSeq then
      let s1 := initSeq s seq
      ({ s1 with received := (s1.received + 1) % 2 ^ 32 }, true)
    else ({ s with badSeq := (seq + 1) % seqMod }, false)
  else ({ s with received := (s.received + 1) % 2 ^ 32 }, true)

/-- §6.4.1 extended highest sequence number: `cycles + max_seq`. -/
def extendedMax (s : SeqState) : Nat := s.cycles + s.maxSeq

/-- Appendix A.3 fraction lost over a reporting interval: 0 when nothing was expected or
the loss is not positive, else `(lost_interval << 8) / expected_interval`, an 8-bit
fixed-point number. The formula fits 8 bits only if the interval received a packet: with
packets expected and none received it gives 256. A.3 relies on the receiver state to rule
that out (once a source is valid, its expected count grows only when `update_seq` counts a
packet), so that interval gives `none` here. -/
def fractionLost (expectedInterval receivedInterval : Nat) : Option (Fin 256) :=
  if h0 : expectedInterval = 0 ∨ expectedInterval ≤ receivedInterval then some 0
  else if h1 : receivedInterval = 0 then none
  else some ⟨(expectedInterval - receivedInterval) * 256 / expectedInterval,
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩

/-- The absolute transit-time difference `|D|` of §6.4.1: RTP timestamps and the arrival
clock are modulo 2^32, so the difference is read as a signed 32-bit value. -/
def absTransitDiff (transit prevTransit : Nat) : Nat :=
  let x := (transit + 2 ^ 32 - prevTransit % 2 ^ 32) % 2 ^ 32
  if x < 2 ^ 31 then x else 2 ^ 32 - x

/-- Appendix A.8 scaled-integer estimator, `s->jitter += d - ((s->jitter + 8) >> 4)`, over
unbounded naturals; the report carries `jitter >> 4`. -/
def jitterStep (j d : Nat) : Nat := j + d - (j + 8) / 16

end Rtp.Spec
