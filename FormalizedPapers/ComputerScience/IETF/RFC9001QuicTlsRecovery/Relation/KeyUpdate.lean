/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Model.KeyUpdate

/-!
# Relation: key update

mvfst picks the RFC 9001 §6.5 receive keys whenever the start packet of the current phase is
the lowest packet number seen in it. With reordering below that start it selects the previous
keys for a packet §6.5 leaves undetermined, where §6.4 requires a KEY_UPDATE_ERROR if that
packet authenticates. Its initiation guard never consults handshake confirmation: a
kernel-checked client trace initiates a key update before HANDSHAKE_DONE.
-/

namespace Quic9002.Relation

open Quic9002.Mvfst

/-- The mvfst cipher for a spec key choice. -/
def toReadCipher : Spec.ReadKeys → ReadCipher
  | .previous => .previous
  | .current => .current
  | .next => .next

/-- **Receive keys.** With previous, current and next ciphers present and the recorded start
packet the lowest packet number of the current phase (or none while the phase has no packet),
mvfst chooses the §6.5 keys whenever §6.5 determines them. -/
theorem oneRttReadCipherToUse_eq_spec (s : ReadCodecState) (phase : Bool) (pns : List Nat)
    (pn : Nat) (hprev : s.hasPreviousOneRttReadCipher = true)
    (hcur : s.hasCurrentOneRttReadCipher = true)
    (hnext : s.hasNextOneRttReadCipher = true)
    (hstart : match s.currentOneRttReadPhaseStartPacketNum with
      | none => pns = []
      | some st => st ∈ pns ∧ ∀ q ∈ pns, st ≤ q)
    (k : Spec.ReadKeys)
    (hk : Spec.selectReadKeys s.currentOneRttReadPhase phase pns pn = some k) :
    oneRttReadCipherToUse s phase pn = some (toReadCipher k) := by
  unfold Spec.selectReadKeys at hk
  unfold oneRttReadCipherToUse
  by_cases hp : phase = s.currentOneRttReadPhase
  · simp only [hp, ↓reduceIte, Option.some.injEq, hcur] at hk ⊢
    subst hk; rfl
  · simp only [hp, ↓reduceIte] at hk ⊢
    cases hs : s.currentOneRttReadPhaseStartPacketNum with
    | none =>
      rw [hs] at hstart
      subst hstart
      simp at hk
    | some st =>
      rw [hs] at hstart
      obtain ⟨hmem, hmin⟩ := hstart
      have hne : pns.isEmpty = false := by
        cases pns with
        | nil => simp at hmem
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hk
      by_cases hlt : pn < st
      · have hall : pns.all (fun q => decide (pn < q)) = true := by
          rw [List.all_eq_true]; intro q hq; have := hmin q hq; simp only [decide_eq_true_eq]; omega
        simp only [hall, ↓reduceIte, Option.some.injEq] at hk
        subst hk
        simp [hlt, hprev, toReadCipher]
      · have hnall : pns.all (fun q => decide (pn < q)) = false := by
          rw [Bool.eq_false_iff]; intro h
          rw [List.all_eq_true] at h
          have := h st hmem; simp only [decide_eq_true_eq] at this; omega
        simp only [hnall, Bool.false_eq_true, ↓reduceIte] at hk
        split at hk
        · simp only [Option.some.injEq] at hk
          subst hk
          simp [hlt, hnext, toReadCipher]
        · exact absurd hk (by simp)

/-- Key Phase 1 is current, its first decrypted packet was 10, previous and next keys exist. -/
def reorderedState : ReadCodecState where
  currentOneRttReadPhase := true
  currentOneRttReadPhaseStartPacketNum := some 10
  hasPreviousOneRttReadCipher := true
  hasCurrentOneRttReadCipher := true
  hasNextOneRttReadCipher := true

/-- **Divergence (§6.4).** Current-phase packets 10 (decrypted first, so the start) and 5,
then a packet 7 under the old Key Phase: §6.5 leaves it undetermined, and if it authenticates
with the old keys §6.4 makes that a KEY_UPDATE_ERROR (newer keys protected packet 5). mvfst
selects the previous keys for it; nothing on that path checks for the error. -/
theorem reordered_below_start :
    Spec.selectReadKeys true false [10, 5] 7 = none ∧
      oneRttReadCipherToUse reorderedState false 7 = some .previous := by
  decide

/-- The initial key generation: Key Phase 0 current with no packet decrypted yet, current and
next ciphers installed, no previous cipher. -/
def initialGeneration : ReadCodecState where
  currentOneRttReadPhase := false
  currentOneRttReadPhaseStartPacketNum := none
  hasPreviousOneRttReadCipher := false
  hasCurrentOneRttReadCipher := true
  hasNextOneRttReadCipher := true

/-- **Divergence (§6.2, outside the formalized slices).** If the peer's first key update
arrives before any packet of the initial key phase, §6.5 leaves the keys undetermined and
§6.2 says to process the packet with the next keys. mvfst looks for the previous cipher,
which does not exist yet, so the packet is `CipherUnavailable` although the next cipher is
installed. -/
theorem first_peer_update_before_any_packet :
    Spec.selectReadKeys false true [] 5 = none ∧
      oneRttReadCipherToUse initialGeneration true 5 = none ∧
      initialGeneration.hasNextOneRttReadCipher = true := by
  decide

/-- A client that initiates key updates, after deriving 1-RTT keys, receiving one 1-RTT
packet and sending 501 1-RTT packets, with no HANDSHAKE_DONE yet. -/
def clientBeforeConfirmation (interval : Nat) : ConnKeyState :=
  ([ClientEvent.oneRttKeysDerived, .recvOneRtt 0 false] ++ List.replicate 501 ClientEvent.sendOneRtt).foldl
    clientStep (keyUpdatingClient interval)

/-- **Divergence (§6.1 MUST).** That client initiates its first key update although the
handshake is not confirmed, which RFC 9001 §6.1 forbids, whatever the configured interval. -/
theorem initiates_before_confirmation (interval : Nat) :
    initiatesKeyUpdate (clientBeforeConfirmation interval) = true ∧
      (clientBeforeConfirmation interval).handshakeConfirmed = false ∧
      Spec.mayInitiateKeyUpdate (clientBeforeConfirmation interval).handshakeConfirmed true
        true = false := by
  simp only [clientBeforeConfirmation, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h : ∀ (n : Nat) (c : ConnKeyState), (List.replicate n ClientEvent.sendOneRtt).foldl
      clientStep c = { c with oneRttWritePacketsSentInCurrentPhase :=
        c.oneRttWritePacketsSentInCurrentPhase + n } := by
    intro n
    induction n with
    | zero => intro c; simp
    | succ n ih =>
      intro c
      rw [List.replicate_succ, List.foldl_cons, ih]
      simp only [clientStep]
      congr 1; omega
  rw [h]
  simp [clientStep, keyUpdatingClient, oneRttReadCipherToUse, afterDecrypt, initiatesKeyUpdate,
    canInitiateKeyUpdate, Spec.mayInitiateKeyUpdate, kFirstKeyUpdatePacketCount]

end Quic9002.Relation
