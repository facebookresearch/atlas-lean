/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Spec.Recovery
import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Model.Recovery

/-!
# Relation: RTT estimation, loss detection, PTO and persistent congestion

Where mvfst follows RFC 9002 the theorems are universally quantified; where it does not,
each divergence has a concrete kernel-checked witness. Classifications are in
IMPLEMENTATION.md.
-/

namespace Quic9002.Relation

open Quic9002.Mvfst

namespace R
export Quic9002.Spec.Recovery (kGranularity smoothedRttTimes8 rttvarTimes4 smoothedRttScaled
  effectiveAckDelay lostByTime pto ptoBeforeSample persistentCongestionDuration
  establishesPersistentCongestion persistentCongestion SentPacket Space)
end R

/-! ## RTT estimation (§5) -/

theorem adjustedRtt_self (r d : Nat) : Mvfst.adjustedRtt r r d = r := by
  unfold Mvfst.adjustedRtt; split <;> omega

/-- **min_rtt (§5.2).** Every update stores the first sample, then the running minimum. -/
theorem updateRtt_mrtt (s : RttState) (r d : Nat) :
    (updateRtt s r d).mrtt = some (Spec.Recovery.minRtt s.mrtt r) := by
  unfold updateRtt Spec.Recovery.minRtt
  by_cases hs : s.srtt = 0 <;> simp only [hs, ↓reduceIte] <;> cases s.mrtt <;> rfl

/-- With `srtt = 0` (no sample on record, or after the collapse in `srtt_collapse`) the next
sample reinitializes the estimator: srtt is the adjusted sample and rttvar half of it. -/
theorem updateRtt_restart (s : RttState) (r d : Nat) (hs : s.srtt = 0) :
    (updateRtt s r d).srtt = Mvfst.adjustedRtt r (Spec.Recovery.minRtt s.mrtt r) d ∧
      (updateRtt s r d).rttvar = Mvfst.adjustedRtt r (Spec.Recovery.minRtt s.mrtt r) d / 2 := by
  unfold updateRtt Spec.Recovery.minRtt
  simp only [hs, ↓reduceIte]
  exact ⟨rfl, rfl⟩

/-- **First sample.** A new connection's first RTT sample sets `smoothed_rtt = latest_rtt`
and `rttvar = latest_rtt / 2` (§5.3), the latter rounded down. -/
theorem updateRtt_first (r d : Nat) :
    (updateRtt RttState.init r d).srtt = r ∧ 2 * (updateRtt RttState.init r d).rttvar ≤ r ∧
      r < 2 * (updateRtt RttState.init r d).rttvar + 2 := by
  simp only [updateRtt, RttState.init, adjustedRtt_self, ↓reduceIte]
  omega_nc

/-- **ACK delay adjustment.** mvfst's adjusted sample is §5.3's whenever the RFC would not cap
the delay (before handshake confirmation, or a delay within max_ack_delay), except exactly
at `latest_rtt = min_rtt + ack_delay` with a nonzero delay. -/
theorem adjustedRtt_eq_spec (latest minRtt ackDelay maxAckDelay : Nat) (confirmed : Bool)
    (hcap : confirmed = false ∨ ackDelay ≤ maxAckDelay)
    (hb : ackDelay = 0 ∨ latest ≠ minRtt + ackDelay) :
    Mvfst.adjustedRtt latest minRtt ackDelay =
      Spec.Recovery.adjustedRtt latest minRtt (R.effectiveAckDelay ackDelay maxAckDelay confirmed) := by
  have he : R.effectiveAckDelay ackDelay maxAckDelay confirmed = ackDelay := by
    unfold Spec.Recovery.effectiveAckDelay
    cases confirmed with
    | false => rfl
    | true =>
      rcases hcap with h | h
      · exact absurd h (by decide)
      · exact Nat.min_eq_left h
  rw [he]
  unfold Mvfst.adjustedRtt Spec.Recovery.adjustedRtt
  repeat' split
  all_goals omega_nc

/-- **Divergence (§5.3 boundary, RFC-permitted).** `latest_rtt = min_rtt + ack_delay` (30 ms
= 20 ms + 10 ms): the pseudocode subtracts (20 ms), mvfst keeps 30 ms. The normative text
only forbids subtracting below min_rtt. -/
theorem adjustedRtt_boundary :
    Mvfst.adjustedRtt 30000 20000 10000 = 30000 ∧
      Spec.Recovery.adjustedRtt 30000 20000 10000 = 20000 := by
  decide

/-- **Divergence (§5.3 MUST).** After confirmation the RFC caps the ACK delay at
max_ack_delay; mvfst subtracts the full reported delay. Whenever mvfst subtracts at all
(`min_rtt + ack_delay < latest_rtt`), its adjusted sample is smaller by exactly the excess. -/
theorem adjustedRtt_uncapped (latest minRtt ackDelay maxAckDelay : Nat)
    (hd : maxAckDelay < ackDelay) (hl : minRtt + ackDelay < latest) :
    Spec.Recovery.adjustedRtt latest minRtt (R.effectiveAckDelay ackDelay maxAckDelay true) =
      Mvfst.adjustedRtt latest minRtt ackDelay + (ackDelay - maxAckDelay) := by
  unfold Spec.Recovery.adjustedRtt Spec.Recovery.effectiveAckDelay Mvfst.adjustedRtt
  simp only [↓reduceIte, Nat.min_eq_right (Nat.le_of_lt hd)]
  repeat' split
  all_goals omega_nc

/-- The other branch of the same divergence: when the raw delay is too large to subtract
(latest 100 ms, min_rtt 20 ms, ACK delay 90 ms), mvfst keeps 100 ms while the RFC subtracts
the 25 ms cap and uses 75 ms. -/
theorem adjustedRtt_uncapped_high :
    Mvfst.adjustedRtt 100000 20000 90000 = 100000 ∧
      Spec.Recovery.adjustedRtt 100000 20000 (R.effectiveAckDelay 90000 25000 true) = 75000 := by
  decide

/-- The same, concretely: latest 100 ms, min_rtt 20 ms, ACK delay 60 ms, max_ack_delay
25 ms: the RFC uses 75 ms, mvfst 40 ms. -/
theorem adjustedRtt_uncapped_example :
    Mvfst.adjustedRtt 100000 20000 60000 = 40000 ∧
      Spec.Recovery.adjustedRtt 100000 20000 (R.effectiveAckDelay 60000 25000 true) = 75000 := by
  decide

/-- The adjusted sample `updateRtt` uses: min_rtt updated with this sample first. -/
def stepAdjusted (s : RttState) (r d : Nat) : Nat :=
  Mvfst.adjustedRtt r (match s.mrtt with | none => r | some m => min m r) d

/-- **Later samples.** With a sample on record (`srtt ≠ 0`), one mvfst update stays within
2 µs below the exact smoothed RTT and the exact rttvar of §5.3 (erratum 7539 order), for the
same adjusted sample. -/
theorem updateRtt_step (s : RttState) (r d : Nat) (hs : s.srtt ≠ 0) :
    8 * (updateRtt s r d).srtt ≤ R.smoothedRttTimes8 s.srtt (stepAdjusted s r d) ∧
      R.smoothedRttTimes8 s.srtt (stepAdjusted s r d) < 8 * (updateRtt s r d).srtt + 16 ∧
      4 * (updateRtt s r d).rttvar ≤ R.rttvarTimes4 s.rttvar s.srtt (stepAdjusted s r d) ∧
      R.rttvarTimes4 s.rttvar s.srtt (stepAdjusted s r d) < 4 * (updateRtt s r d).rttvar + 8 := by
  have hsrtt : (updateRtt s r d).srtt = s.srtt * 7 / 8 + stepAdjusted s r d / 8 := by
    simp only [updateRtt, hs, ↓reduceIte, stepAdjusted, kRttAlpha]; rfl
  have hvar : (updateRtt s r d).rttvar = s.rttvar * 3 / 4 +
      (if stepAdjusted s r d < s.srtt then s.srtt - stepAdjusted s r d
       else stepAdjusted s r d - s.srtt) / 4 := by
    simp only [updateRtt, hs, ↓reduceIte, stepAdjusted, kRttBeta]; rfl
  rw [hsrtt, hvar]
  unfold Spec.Recovery.smoothedRttTimes8 Spec.Recovery.rttvarTimes4 Spec.Recovery.absDiff
  generalize stepAdjusted s r d = a
  repeat' split
  all_goals omega_nc

/-- The smoothed RTT `updateRtt` computes once a sample is on record (`kRttAlpha = 8`). -/
theorem updateRtt_srtt (s : RttState) (r d : Nat) (hs : s.srtt ≠ 0) :
    (updateRtt s r d).srtt = s.srtt * 7 / 8 + stepAdjusted s r d / 8 := by
  simp only [updateRtt, hs, ↓reduceIte, stepAdjusted, kRttAlpha]; rfl

/-- mvfst's smoothed RTT after the adjusted samples `adj`, from `m` (`updateRtt_srtt`). -/
def mvfstSmoothed (m : Nat) (adj : List Nat) : Nat :=
  adj.foldl (fun m a => m * 7 / 8 + a / 8) m

theorem mul_div_mod_split (P x : Nat) : 8 * (P * (x / 8)) + P * (x % 8) = P * x := by
  have h := congrArg (P * ·) (Nat.div_add_mod x 8)
  simp only [Nat.mul_add] at h
  rw [Nat.mul_left_comm] at h
  exact h

theorem mul_mod_le (P x : Nat) : P * (x % 8) ≤ 7 * P := by
  rw [Nat.mul_comm 7 P]; exact Nat.mul_le_mul_left P (by have := Nat.mod_lt x (by decide : 8 > 0); omega)

theorem smoothed_drift_aux (adj : List Nat) (D P m : Nat) (h1 : P * m ≤ D)
    (h2 : D ≤ P * (m + 14)) :
    (adj.foldl (fun (acc : Nat × Nat) a => (7 * acc.1 + acc.2 * a, 8 * acc.2)) (D, P)).2 *
        mvfstSmoothed m adj ≤
      (adj.foldl (fun (acc : Nat × Nat) a => (7 * acc.1 + acc.2 * a, 8 * acc.2)) (D, P)).1 ∧
    (adj.foldl (fun (acc : Nat × Nat) a => (7 * acc.1 + acc.2 * a, 8 * acc.2)) (D, P)).1 ≤
      (adj.foldl (fun (acc : Nat × Nat) a => (7 * acc.1 + acc.2 * a, 8 * acc.2)) (D, P)).2 *
        (mvfstSmoothed m adj + 14) := by
  induction adj generalizing D P m with
  | nil => exact ⟨h1, h2⟩
  | cons a as ih =>
    simp only [mvfstSmoothed, List.foldl_cons] at ih ⊢
    have A := mul_div_mod_split P (m * 7)
    have B := mul_div_mod_split P a
    have C : P * (m * 7) = 7 * (P * m) := by rw [Nat.mul_comm m 7, Nat.mul_left_comm]
    have E : 8 * P * (m * 7 / 8 + a / 8) = 8 * (P * (m * 7 / 8)) + 8 * (P * (a / 8)) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    have F : 8 * P * (m * 7 / 8 + a / 8 + 14) =
        8 * (P * (m * 7 / 8)) + 8 * (P * (a / 8)) + 8 * (P * 14) := by
      rw [Nat.mul_add, E, Nat.mul_assoc]
    have G : P * (m + 14) = P * m + P * 14 := Nat.mul_add P m 14
    have M1 := mul_mod_le P (m * 7)
    have M2 := mul_mod_le P a
    apply ih
    · rw [E]; omega
    · rw [F]; omega

/-- **Bounded drift.** From the same starting value and for the same adjusted samples, the
recurrence `updateRtt` applies while srtt stays nonzero (`updateRtt_srtt`) is at most 14 µs
below the exact §5.3 value: with `(D, P) = smoothedRttScaled s adj` (the exact value is
`D / P`), `P * m ≤ D ≤ P * (m + 14)`. It does not cover a reset through the `srtt = 0`
sentinel (`srtt_collapse`) or differently adjusted samples (the uncapped ACK delay). -/
theorem smoothed_drift (s : Nat) (adj : List Nat) :
    (R.smoothedRttScaled s adj).2 * mvfstSmoothed s adj ≤ (R.smoothedRttScaled s adj).1 ∧
      (R.smoothedRttScaled s adj).1 ≤ (R.smoothedRttScaled s adj).2 * (mvfstSmoothed s adj + 14) :=
  smoothed_drift_aux adj s 1 s (by omega) (by omega)

/-- **Divergence (sentinel).** `srtt == 0us` doubles as "no sample": two 1 µs samples drive
mvfst's smoothed RTT to 0 (the exact value stays 1 µs), and the next sample restarts the
estimator (`updateRtt_restart`). -/
theorem srtt_collapse :
    (onRttSample (onRttSample RttState.init 1 0) 1 0).srtt = 0 ∧ R.smoothedRttTimes8 1 1 = 8 := by
  decide

/-! ## Loss detection (§6.1) -/

/-- **Packet threshold.** Without a timeout or a skipped packet number, mvfst declares a
packet lost exactly when it trails the largest acknowledged packet by more than
`reorderingThreshold`. -/
theorem declaredLost_reorder_iff (largestAcked pn elapsed delay reorderingThreshold : Nat)
    (ht : elapsed ≤ delay) :
    Mvfst.declaredLost largestAcked pn elapsed delay reorderingThreshold none =
      decide (pn + reorderingThreshold + 1 ≤ largestAcked) := by
  unfold Mvfst.declaredLost
  by_cases h : largestAcked ≤ pn
  · simp only [h, ↓reduceIte]
    exact (decide_eq_false (by omega)).symm
  · simp only [h, ↓reduceIte]
    have hm : max largestAcked pn = largestAcked := Nat.max_eq_left (by omega)
    have ht' : decide (delay < elapsed) = false := decide_eq_false (by omega)
    rw [hm, ht', Bool.false_or]
    exact decide_eq_decide.mpr (by omega_nc)

/-- **Divergence (§6.1.1).** So the default threshold 3 acts as kPacketThreshold 4: a packet
3 behind the largest acknowledged one is lost under the RFC and kept by mvfst. -/
theorem packetThreshold_three :
    Mvfst.declaredLost 3 0 0 0 kReorderingThreshold none = false ∧
      Spec.Recovery.declaredLost 3 0 0 0 0 = true := by
  decide

/-- **Time threshold.** With the default 5/4 multiplier and `max(srtt, latest_rtt) ≥ 800 µs`,
mvfst never declares a packet lost by time earlier than §6.1.2 allows. -/
theorem timeLoss_sound (srtt lrtt elapsed : Nat) (h : 800 ≤ max srtt lrtt)
    (hl : delayUntilLost srtt lrtt kDefaultTimeReorderingThreshDividend
      kDefaultTimeReorderingThreshDivisor < elapsed) :
    R.lostByTime elapsed srtt lrtt = true := by
  unfold delayUntilLost kDefaultTimeReorderingThreshDividend kDefaultTimeReorderingThreshDivisor at hl
  unfold Spec.Recovery.lostByTime Spec.Recovery.kTimeThresholdNum Spec.Recovery.kTimeThresholdDen
    Spec.Recovery.kGranularity
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega_nc

/-- **Divergence (§6.1.2 MUST).** No kGranularity floor: srtt = latest_rtt = 100 µs and a
packet sent 200 µs before the ACK; mvfst declares it lost (200 > 125), while the threshold
must be at least the timer granularity, here the RFC's recommended 1 ms. -/
theorem timeLoss_below_granularity :
    Mvfst.declaredLost 1 0 200 (delayUntilLost 100 100 5 4) kReorderingThreshold none = true ∧
      Spec.Recovery.declaredLost 1 0 200 100 100 = false := by
  decide

/-! ## Probe timeout (§6.2) -/

/-- **PTO.** With an RTT sample and `4 * rttvar ≥ kGranularity`, mvfst's PTO is the §6.2.1
Application Data formula evaluated with `min(largest observed ACK delay, peer
max_ack_delay)` in place of the peer's max_ack_delay; the two agree only when the observed
maximum reaches the peer's value (`pto_appdata_observed_below_peer`). -/
theorem calculatePTO_eq_spec (srtt rttvar obs peer initialRtt : Nat) (hs : srtt ≠ 0)
    (hv : R.kGranularity ≤ 4 * rttvar) :
    calculatePTO srtt rttvar obs peer initialRtt = R.pto srtt rttvar (min obs peer) .appData := by
  unfold calculatePTO Spec.Recovery.pto
  simp only [hs, ↓reduceIte]
  omega

/-- **Divergence (§6.2.1 formula).** With srtt 100 µs, rttvar 0 and no observed ACK delay,
mvfst's PTO value is 100 µs and `calculateAlarmDuration` returns 0 ms once the deadline has
passed, while the RFC's formula gives at least kGranularity. The transport schedules the timer
for at least one event-base tick, which is what keeps the waiting period itself from expiring
immediately; the unfloored value is used directly by the persistent congestion duration and
the backoff. -/
theorem pto_below_granularity :
    calculatePTO 100 0 0 kMaxAckTimeout kDefaultInitialRtt = 100 ∧
      alarmDurationMs (0 + ptoWithBackoff 100 0) 150 = 0 ∧
      R.kGranularity ≤ R.pto 100 0 0 .initial := by
  decide

/-- **Divergence (§6.2.1).** In the Initial and Handshake spaces the RFC sets max_ack_delay to
0; mvfst adds the observed delay (here 5 ms) in every space. -/
theorem pto_handshake_ackDelay :
    calculatePTO 50000 10000 5000 kMaxAckTimeout kDefaultInitialRtt = 95000 ∧
      R.pto 50000 10000 kMaxAckTimeout .handshake = 90000 := by
  decide

/-- **Divergence (§6.2.1 formula).** The variance term has no kGranularity floor at any RTT:
srtt 50 ms, rttvar 0 and ACK delays of 25 ms give mvfst 75 ms and the RFC 76 ms (persistent
congestion durations 225 ms and 228 ms). -/
theorem pto_variance_floor :
    calculatePTO 50000 0 25000 kMaxAckTimeout kDefaultInitialRtt = 75000 ∧
      R.pto 50000 0 kMaxAckTimeout .appData = 76000 ∧
      R.persistentCongestionDuration 50000 0 kMaxAckTimeout = 228000 := by
  decide

/-- **Divergence (§6.2.1).** In the Application Data space mvfst adds the smaller of the
largest observed ACK delay and the peer's max_ack_delay: with no ACK delay observed yet,
srtt 50 ms and rttvar 10 ms, its PTO is 90 ms where the RFC's is 115 ms. -/
theorem pto_appdata_observed_below_peer :
    calculatePTO 50000 10000 0 kMaxAckTimeout kDefaultInitialRtt = 90000 ∧
      R.pto 50000 10000 kMaxAckTimeout .appData = 115000 := by
  decide

/-- **Divergence (§6.2.2), two parts.** Before any sample mvfst's PTO is `2 * initialRtt`:
100 ms with its 50 ms default, against the RFC's `kInitialRtt + 4 * kInitialRtt / 2` = 999 ms
with the SHOULD value 333 ms. -/
theorem pto_before_sample :
    calculatePTO 0 0 0 kMaxAckTimeout kDefaultInitialRtt = 100000 ∧
      R.ptoBeforeSample kMaxAckTimeout .initial = 999000 := by
  decide

/-- The formula part alone: with mvfst's initial RTT set to the RFC's 333 ms, mvfst's
pre-sample PTO is 666 ms (`2 * initialRtt`) where the RFC's estimator gives 999 ms
(`3 * initialRtt` in the Initial space). -/
theorem pto_before_sample_same_initial_rtt :
    calculatePTO 0 0 0 kMaxAckTimeout Spec.Recovery.kInitialRtt = 666000 ∧
      R.ptoBeforeSample kMaxAckTimeout .initial = 999000 := by
  decide

/-- **Backoff.** mvfst doubles the PTO per expiry as §6.2.1 does, up to 31 doublings.
Connections close after `maxNumPTOs` (default `kDefaultMaxNumPTO = 7`); a setting of 33 or more
would hold the PTO at 2^31 times instead of doubling. -/
theorem ptoWithBackoff_eq (p c : Nat) (hc : c ≤ 31) :
    Mvfst.ptoWithBackoff p c = Spec.Recovery.ptoWithBackoff p c := by
  unfold Mvfst.ptoWithBackoff Spec.Recovery.ptoWithBackoff
  rw [Nat.min_eq_left hc]

/-- **Divergence (§6.2.1).** A client whose first Initial packet is acknowledged, before any
Handshake acknowledgment or confirmation: mvfst resets the PTO backoff (here from 2 to 0);
the RFC keeps it, to protect a server still validating the client's address. -/
theorem pto_backoff_reset_client_initial :
    ptoCountAfterAck 2 true = 0 ∧ Spec.Recovery.resetsPtoBackoff true false false = false := by
  decide

/-- Servers, and clients past address validation, reset the backoff on a new acknowledgment
as mvfst does. -/
theorem ptoCountAfterAck_eq_spec (ptoCount : Nat) (isClient hsAck confirmed : Bool)
    (h : Spec.Recovery.resetsPtoBackoff isClient hsAck confirmed = true) :
    ptoCountAfterAck ptoCount true = (if Spec.Recovery.resetsPtoBackoff isClient hsAck confirmed
      then 0 else ptoCount) := by
  rw [h]; rfl

/-! ## Persistent congestion (§7.6) -/

/-- The persistent congestion duration is the Application Data PTO times the threshold. -/
theorem persistentCongestionDuration_eq (s v m : Nat) :
    R.persistentCongestionDuration s v m =
      R.pto s v m .appData * Spec.Recovery.kPersistentCongestionThreshold := by
  unfold Spec.Recovery.persistentCongestionDuration Spec.Recovery.pto
  simp

/-- **Completeness for one pair.** When §7.6.2 establishes persistent congestion from two lost
packets with duration `pto * 3`, `isPersistentCongestion` does too when called with the same
PTO and those two send times as the period, given any subset of the acknowledged packets.
Its caller passes the earliest and latest lost send times of the whole loss event instead,
which can miss a qualifying interior pair (`pc_interior_pair_missed`). -/
theorem persistentCongestion_complete (p : Nat) (firstRttSample : Option Nat)
    (acked newlyAcked : List Nat) (hsub : ∀ t, t ∈ newlyAcked → t ∈ acked)
    (a b : R.SentPacket)
    (h : R.establishesPersistentCongestion (p * 3) firstRttSample acked a b = true) :
    Mvfst.isPersistentCongestion (some p) a.timeSent b.timeSent newlyAcked = true := by
  unfold Spec.Recovery.establishesPersistentCongestion at h
  unfold Mvfst.isPersistentCongestion kPersistentCongestionThreshold
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨_, _⟩, hdur⟩, hall⟩, _⟩ := h
  refine ⟨by omega, fun t ht => hall t (hsub t ht)⟩

/-- A connection after one 50 ms RTT sample: srtt 50 ms, rttvar 25 ms. -/
def afterFirstSample : RttState := onRttSample RttState.init 50000 0

/-- **Divergence (§7.6.2 SHOULD NOT, B.8).** Lost packets sent at 0 ms and 650 ms; the ACK
arriving at 750 ms for a packet sent at 700 ms gives the first RTT sample, 50 ms. mvfst
establishes persistent congestion (3 PTO = 450 ms ≤ 650 ms); the RFC does not start the
period before the first sample. -/
theorem pc_before_first_sample :
    persistentCongestionOnAck afterFirstSample kMaxAckTimeout kDefaultInitialRtt 0 650000
        [700000] = true ∧
      R.persistentCongestion (R.persistentCongestionDuration 50000 25000 kMaxAckTimeout)
        (some 750000) [700000] [⟨0, true⟩, ⟨650000, true⟩] = false := by
  decide

/-- **Divergence (§7.6.2 boundary).** A lost period of exactly 3 PTO: mvfst's `>=` declares
persistent congestion; the RFC requires the duration to be exceeded. -/
theorem pc_boundary :
    Mvfst.isPersistentCongestion (some 100000) 0 300000 [] = true ∧
      R.establishesPersistentCongestion (100000 * 3) (some 0) [] ⟨1, true⟩ ⟨300001, true⟩ =
        false := by
  decide

/-- **Divergence (§7.6.2).** A packet sent inside the lost period but acknowledged by an
earlier ACK: the RFC's "none of the packets sent between ... are acknowledged" fails, while
mvfst inspects only the packets this ACK frame acknowledges. -/
theorem pc_earlier_ack :
    Mvfst.isPersistentCongestion (some 100000) 1000 500000 [] = true ∧
      R.establishesPersistentCongestion (100000 * 3) (some 0) [200000] ⟨1000, true⟩
        ⟨500000, true⟩ = false := by
  decide

/-- **Divergence (§7.6.2).** Lost packets sent at 1 ms, 200 ms and 600 ms, acknowledged
packets sent at 100 ms and 900 ms, PTO 100 ms: the pair 200 ms → 600 ms establishes
persistent congestion, but mvfst checks only 1 ms → 600 ms, which contains the acknowledged
packet at 100 ms, and does not. -/
theorem pc_interior_pair_missed :
    Mvfst.isPersistentCongestion (some 100000) 1000 600000 [100000, 900000] = false ∧
      R.persistentCongestion (100000 * 3) (some 0) [100000, 900000]
        [⟨1000, true⟩, ⟨200000, true⟩, ⟨600000, true⟩] = true := by
  decide

end Quic9002.Relation
