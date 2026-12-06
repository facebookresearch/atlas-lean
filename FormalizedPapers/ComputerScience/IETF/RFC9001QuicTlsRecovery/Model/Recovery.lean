/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/state/QuicStateFunctions.cpp`, `quic/state/AckHandlers.cpp`, `quic/loss/QuicLossFunctions.h`, `quic/loss/QuicLossFunctions.cpp` and `quic/QuicConstants.h` from mvfst (https://github.com/meta/mvfst), commit `a53d98a904db82930a35cb0832313aec15e414e0`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Bytes

/-!
# mvfst model: RTT estimation, loss detection, PTO and persistent congestion

Transcribed from mvfst `quic/state/QuicStateFunctions.cpp` (`updateRtt`),
`quic/state/AckHandlers.cpp` (`updateRttForLargestAckedPacket`, the persistent congestion
call in `updateCongestionControllerForAck`), `quic/loss/QuicLossFunctions.{h,cpp}`
(`calculatePTO`, `computeLossTimerDeadline`, `calculateAlarmDuration`, `detectLossPackets`,
`processOutstandingsForLoss`, `isPersistentCongestion`) and the defaults of
`quic/QuicConstants.h`. Durations are natural numbers of
microseconds and time points microseconds on a common clock. `std::chrono::microseconds` is a
signed 64-bit count, so the model is the source only while values and intermediates stay
below 2^63: `srtt * 7` needs srtt below 1.3·10^18 µs, and the backoff `pto * 2^31` needs a
PTO below 2^32 µs (about 72 minutes). Time point differences are signed in the source and
truncated here, so `isPersistentCongestion` is the source only for ordered endpoints.
Configuration settings appear as parameters where the theorems quantify over them, defaults
otherwise.
-/

namespace Quic9002.Mvfst

/-! ## Constants (QuicConstants.h) -/

/-- `kRttAlpha`. -/
def kRttAlpha : Nat := 8
/-- `kRttBeta`. -/
def kRttBeta : Nat := 4
/-- `kDefaultInitialRtt` = 50 ms ("We deliberately ignore that recommendation"). -/
def kDefaultInitialRtt : Nat := 50000
/-- `kReorderingThreshold`. -/
def kReorderingThreshold : Nat := 3
/-- `kDefaultTimeReorderingThreshDividend`. -/
def kDefaultTimeReorderingThreshDividend : Nat := 5
/-- `kDefaultTimeReorderingThreshDivisor`. -/
def kDefaultTimeReorderingThreshDivisor : Nat := 4
/-- `kPersistentCongestionThreshold`. -/
def kPersistentCongestionThreshold : Nat := 3
/-- `kMaxAckTimeout`, the default `peerMaxAckDelay` (StateData.h). -/
def kMaxAckTimeout : Nat := 25000
/-- `kDefaultMaxNumPTO`. -/
def kDefaultMaxNumPTO : Nat := 7

/-! ## RTT (QuicStateFunctions.cpp, AckHandlers.cpp) -/

/-- The `LossState` fields of `updateRtt` that the theorems use; the no-ACK-delay minimum and
the raw last-sample fields it also writes are not modeled. `mrtt = none` is its initial value
`kDefaultMinRtt = std::chrono::microseconds::max()`. -/
structure RttState where
  /-- The minimum RTT; `none` before the first sample. -/
  mrtt : Option Nat
  /-- The smoothed RTT; 0 before the first sample. -/
  srtt : Nat
  /-- The RTT variation. -/
  rttvar : Nat
  /-- The latest RTT sample. -/
  lrtt : Nat
  /-- The largest ACK delay observed. -/
  maxAckDelay : Nat
  deriving DecidableEq, Repr

/-- A new connection's `LossState`. -/
def RttState.init : RttState := ⟨none, 0, 0, 0, 0⟩

/-- mvfst's ACK-delay adjustment: `rttSample > ackDelay && rttSample > mrtt + ackDelay`, with
`mrtt` already updated by this sample. -/
def adjustedRtt (rttSample mrtt ackDelay : Nat) : Nat :=
  if ackDelay < rttSample ∧ mrtt + ackDelay < rttSample then rttSample - ackDelay else rttSample

/-- `updateRtt(conn, rttSample, ackDelay)`: `srtt == 0us` marks "no sample yet"; chrono
division truncates. -/
def updateRtt (s : RttState) (rttSample ackDelay : Nat) : RttState :=
  let mrtt := match s.mrtt with
    | none => rttSample
    | some m => min m rttSample
  let maxAckDelay := max s.maxAckDelay ackDelay
  let adj := adjustedRtt rttSample mrtt ackDelay
  if s.srtt = 0 then
    { mrtt := some mrtt, srtt := adj, rttvar := adj / 2, lrtt := rttSample, maxAckDelay }
  else
    let rttvar := s.rttvar * (kRttBeta - 1) / kRttBeta +
      (if adj < s.srtt then s.srtt - adj else adj - s.srtt) / kRttBeta
    let srtt := s.srtt * (kRttAlpha - 1) / kRttAlpha + adj / kRttAlpha
    { mrtt := some mrtt, srtt, rttvar, lrtt := rttSample, maxAckDelay }

/-- `updateRttForLargestAckedPacket` from the zero check on: the caller has already chosen an
eligible sample (the largest acknowledged packet, newly acknowledged, not an implicit ACK)
and converted it (ceiled to microseconds, with the receive-time fallback); those steps are
not modeled. A zero sample is ignored; `frame.ackDelay` is passed through unclamped. -/
def onRttSample (s : RttState) (rttSample ackDelay : Nat) : RttState :=
  if rttSample = 0 then s else updateRtt s rttSample ackDelay

/-! ## Loss detection (QuicLossFunctions.cpp) -/

/-- `detectLossPackets`: `rttSample = max(srtt, lrtt)`, `delayUntilLost = rttSample *
timeReorderingThreshDividend / timeReorderingThreshDivisor` (truncating). -/
def delayUntilLost (srtt lrtt dividend divisor : Nat) : Nat :=
  max srtt lrtt * dividend / divisor

/-- `processOutstandingsForLoss`, one outstanding packet of the space that is neither
scheduled for destruction nor already declared lost: the loop stops at `currentPacketNum >=
largestAcked`; otherwise the packet is lost by timeout (`lossTime - time > delayUntilLost`,
`elapsed` here) or by reordering (`reorderDistance > reorderingThreshold`, one more when a
skipped packet number lies in `[currentPacketNum, largestAcked]`). The source's threshold is
a `uint32_t`, so the model is the source only for thresholds below 2^32 − 1, where adding one
cannot wrap (mvfst sets it to 3 or, adaptively, to an observed reorder distance). -/
def declaredLost (largestAcked pn elapsed delay reorderingThreshold : Nat)
    (skippedPacketNum : Option Nat) : Bool :=
  if largestAcked ≤ pn then false
  else
    let largestAckedForComparison := max largestAcked pn
    let lostByTimeout := decide (delay < elapsed)
    let reorderDistance := largestAckedForComparison - pn
    let threshold := match skippedPacketNum with
      | some s =>
        if pn ≤ s ∧ s ≤ largestAckedForComparison then reorderingThreshold + 1
        else reorderingThreshold
      | none => reorderingThreshold
    lostByTimeout || decide (threshold < reorderDistance)

/-! ## PTO (QuicLossFunctions.{h,cpp}) -/

/-- `calculatePTO`: `2 * initialRtt` before any sample, else `srtt + 4 * rttvar +
min(maxAckDelay, peerMaxAckDelay)`, where `maxAckDelay` is the largest ACK delay observed. -/
def calculatePTO (srtt rttvar maxAckDelay peerMaxAckDelay initialRtt : Nat) : Nat :=
  if srtt = 0 then 2 * initialRtt else srtt + 4 * rttvar + min maxAckDelay peerMaxAckDelay

/-- `computeLossTimerDeadline`, PTO branch: `pto *= 1ULL << min(ptoCount, 31)`, deadline
`lastRetransmittablePacketSentTime + pto`. -/
def ptoWithBackoff (pto ptoCount : Nat) : Nat := pto * 2 ^ min ptoCount 31

/-- `handleAckForLoss`: `ptoCount = 0` whenever the ACK newly acknowledges a packet, in any
packet number space, at client and server alike. -/
def ptoCountAfterAck (ptoCount : Nat) (newlyAcked : Bool) : Nat :=
  if newlyAcked then 0 else ptoCount

/-- `calculateAlarmDuration`, duration only (the `AlarmMethod` it also returns is not
modeled): remaining time ceiled to milliseconds, or 0 once the deadline has passed (the
transport then schedules the timer for at least one event-base tick). -/
def alarmDurationMs (deadline now : Nat) : Nat :=
  if now < deadline then (deadline - now + 999) / 1000 else 0

/-! ## Persistent congestion (QuicLossFunctions.cpp, AckHandlers.cpp) -/

/-- `isPersistentCongestion(pto, lostPeriodStart, lostPeriodEnd, ack)`: false without a PTO;
else the lost period must be at least `pto * kPersistentCongestionThreshold` and no packet
acknowledged by this ACK frame (`ackedTimes`: their send times) may have been sent inside it.
The source for `lostPeriodStart ≤ lostPeriodEnd`, which its caller passes (the smallest and
largest lost send times); with the endpoints reversed the source's signed difference is
negative, while `Nat` subtraction gives 0. -/
def isPersistentCongestion (pto : Option Nat) (lostPeriodStart lostPeriodEnd : Nat)
    (ackedTimes : List Nat) : Bool :=
  match pto with
  | none => false
  | some p =>
    decide (p * kPersistentCongestionThreshold ≤ lostPeriodEnd - lostPeriodStart) &&
      ackedTimes.all (fun t => !(decide (lostPeriodStart ≤ t) && decide (t ≤ lostPeriodEnd)))

/-- The caller in `updateCongestionControllerForAck`: no PTO while `srtt == 0`, else
`calculatePTO`; the period runs from the smallest to the largest lost send time of this loss
event, in whichever packet number space it occurred. -/
def persistentCongestionOnAck (s : RttState) (peerMaxAckDelay initialRtt : Nat)
    (smallestLostSentTime largestLostSentTime : Nat) (ackedTimes : List Nat) : Bool :=
  isPersistentCongestion
    (if s.srtt = 0 then none
     else some (calculatePTO s.srtt s.rttvar s.maxAckDelay peerMaxAckDelay initialRtt))
    smallestLostSentTime largestLostSentTime ackedTimes

end Quic9002.Mvfst
