/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Bytes

/-!
# Spec: RTT estimation, loss detection, PTO and persistent congestion

RFC 9002 §5, §6.1, §6.2.1-6.2.2 and §7.6, with the pseudocode of Appendices A.7, A.8, A.10
and B.8. Durations and times are natural numbers of microseconds. The RFC's RTT estimator
uses exact fractions (7/8, 1/8, 3/4, 1/4, 1/2); this file keeps them exact by stating each
update scaled by its denominator, so no rounding is built into the spec.
-/

namespace Quic9002.Spec.Recovery

/-- kPacketThreshold (§6.1.1, RECOMMENDED 3). -/
def kPacketThreshold : Nat := 3
/-- kTimeThreshold = 9/8 (§6.1.2, RECOMMENDED): numerator. -/
def kTimeThresholdNum : Nat := 9
/-- kTimeThreshold = 9/8: denominator. -/
def kTimeThresholdDen : Nat := 8
/-- kGranularity (§6.1.2, RECOMMENDED 1 ms), in microseconds. -/
def kGranularity : Nat := 1000
/-- kInitialRtt (§6.2.2: "SHOULD be set to 333 milliseconds"), in microseconds. -/
def kInitialRtt : Nat := 333000
/-- kPersistentCongestionThreshold (§7.6.1, RECOMMENDED 3). -/
def kPersistentCongestionThreshold : Nat := 3

/-! ## RTT estimation (§5) -/

/-- §5.2: min_rtt is the first RTT sample, then the minimum of min_rtt and latest_rtt. -/
def minRtt (prev : Option Nat) (latest : Nat) : Nat :=
  match prev with
  | none => latest
  | some m => min m latest

/-- §5.3 / A.7: "if (handshake confirmed): ack_delay = min(ack_delay, max_ack_delay)". -/
def effectiveAckDelay (ackDelay maxAckDelay : Nat) (handshakeConfirmed : Bool) : Nat :=
  if handshakeConfirmed then min ackDelay maxAckDelay else ackDelay

/-- §5.3: "adjusted_rtt = latest_rtt; if (latest_rtt >= min_rtt + ack_delay): adjusted_rtt =
latest_rtt - ack_delay". `minRtt` already includes this sample (A.7 updates it first). -/
def adjustedRtt (latestRtt minRtt ackDelay : Nat) : Nat :=
  if minRtt + ackDelay ≤ latestRtt then latestRtt - ackDelay else latestRtt

/-- `|a - b|`. -/
def absDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- §5.3 with erratum 7539 (Verified): `smoothed_rtt' = 7/8 * smoothed_rtt + 1/8 *
adjusted_rtt`, times 8. -/
def smoothedRttTimes8 (smoothedRtt adjusted : Nat) : Nat := 7 * smoothedRtt + adjusted

/-- `rttvar' = 3/4 * rttvar + 1/4 * abs(smoothed_rtt - adjusted_rtt)`, times 4, with the
smoothed RTT before this sample (erratum 7539 orders rttvar first). -/
def rttvarTimes4 (rttvar smoothedRtt adjusted : Nat) : Nat :=
  3 * rttvar + absDiff smoothedRtt adjusted

/-- The exact smoothed RTT after the adjusted samples `adj`, starting from `s`: returns
`(8 ^ n * smoothed_rtt, 8 ^ n)` for `n` samples, both natural numbers. -/
def smoothedRttScaled (s : Nat) (adj : List Nat) : Nat × Nat :=
  adj.foldl (fun (acc : Nat × Nat) a => (7 * acc.1 + acc.2 * a, 8 * acc.2)) (s, 1)

/-! ## Loss detection (§6.1, A.10) -/

/-- §6.1.1 / A.10: `largest_acked >= packet_number + kPacketThreshold`. -/
def lostByPacketThreshold (largestAcked pn : Nat) : Bool :=
  decide (pn + kPacketThreshold ≤ largestAcked)

/-- §6.1.2 / A.10: `loss_delay = max(kTimeThreshold * max(latest_rtt, smoothed_rtt),
kGranularity)` and `time_sent <= now - loss_delay`, for a packet sent `elapsed` µs ago:
`elapsed ≥ 9/8 * max(..)` (multiplied out) and `elapsed ≥ kGranularity`. -/
def lostByTime (elapsed smoothedRtt latestRtt : Nat) : Bool :=
  decide (kTimeThresholdNum * max smoothedRtt latestRtt ≤ kTimeThresholdDen * elapsed) &&
    decide (kGranularity ≤ elapsed)

/-- §6.1: an unacknowledged in-flight packet "sent prior to an acknowledged packet" is
declared lost by either threshold. -/
def declaredLost (largestAcked pn elapsed smoothedRtt latestRtt : Nat) : Bool :=
  decide (pn < largestAcked) &&
    (lostByPacketThreshold largestAcked pn || lostByTime elapsed smoothedRtt latestRtt)

/-! ## Probe timeout (§6.2) -/

/-- Packet number spaces. -/
inductive Space where
  | initial
  | handshake
  | appData
  deriving DecidableEq, Repr

/-- §6.2.1: `PTO = smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay`, where
"max_ack_delay ... is set to 0" for the Initial and Handshake spaces. -/
def pto (smoothedRtt rttvar maxAckDelay : Nat) (space : Space) : Nat :=
  smoothedRtt + max (4 * rttvar) kGranularity + (if space = .appData then maxAckDelay else 0)

/-- §6.2.2 with §5.3: before any RTT sample, `smoothed_rtt = kInitialRtt` and `rttvar =
kInitialRtt / 2` (166500 µs, exact). -/
def ptoBeforeSample (maxAckDelay : Nat) (space : Space) : Nat :=
  pto kInitialRtt (kInitialRtt / 2) maxAckDelay space

/-- §6.2.1: each expiry doubles the period; A.8 multiplies the whole period, max_ack_delay
included, by `2 ^ pto_count`. -/
def ptoWithBackoff (period ptoCount : Nat) : Nat := period * 2 ^ ptoCount

/-- §6.2.1 / A.7: an acknowledgment resets `pto_count` "unless the client is unsure if the
server has validated the client's address": servers always reset; a client resets once it has
received an acknowledgment of a Handshake packet or the handshake is confirmed
(`PeerCompletedAddressValidation`). -/
def resetsPtoBackoff (isClient handshakeAckReceived handshakeConfirmed : Bool) : Bool :=
  !isClient || handshakeAckReceived || handshakeConfirmed

/-- §6.2.1: "The PTO period MUST be at least kGranularity". -/
theorem pto_ge_granularity (s v m : Nat) (space : Space) : kGranularity ≤ pto s v m space := by
  unfold pto; split <;> omega

/-! ## Persistent congestion (§7.6, B.8) -/

/-- A sent packet as persistent congestion sees it. -/
structure SentPacket where
  /-- The send time. -/
  timeSent : Nat
  /-- Whether the packet is ack-eliciting. -/
  ackEliciting : Bool
  deriving DecidableEq, Repr

/-- §7.6.1: `(smoothed_rtt + max(4*rttvar, kGranularity) + max_ack_delay) *
kPersistentCongestionThreshold`, max_ack_delay included in every space. -/
def persistentCongestionDuration (smoothedRtt rttvar maxAckDelay : Nat) : Nat :=
  (smoothedRtt + max (4 * rttvar) kGranularity + maxAckDelay) * kPersistentCongestionThreshold

/-- §7.6.2 for two lost packets `a` and `b`: both ack-eliciting; "the duration between the
send times of these two packets exceeds the persistent congestion duration"; "none of the
packets sent between the send times of these two packets are acknowledged" (`acked`: send
times of every acknowledged packet, in any space and by any ACK; endpoints included,
interpretation); and "a prior RTT sample existed when these two packets were sent" (B.8 keeps
lost packets with `time_sent > first_rtt_sample`). -/
def establishesPersistentCongestion (duration : Nat) (firstRttSample : Option Nat)
    (acked : List Nat) (a b : SentPacket) : Bool :=
  a.ackEliciting && b.ackEliciting && decide (a.timeSent + duration < b.timeSent) &&
    acked.all (fun t => !(decide (a.timeSent ≤ t) && decide (t ≤ b.timeSent))) &&
    (match firstRttSample with
     | some t => decide (t < a.timeSent)
     | none => false)

/-- Persistent congestion: some pair of packets declared lost by this acknowledgment
qualifies. -/
def persistentCongestion (duration : Nat) (firstRttSample : Option Nat) (acked : List Nat)
    (lost : List SentPacket) : Bool :=
  lost.any fun a => lost.any fun b =>
    establishesPersistentCongestion duration firstRttSample acked a b

end Quic9002.Spec.Recovery
