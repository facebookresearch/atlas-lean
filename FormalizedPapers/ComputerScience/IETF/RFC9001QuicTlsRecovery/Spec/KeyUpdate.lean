/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Bytes

/-!
# Spec: key update

RFC 9001 §6.1 (when an endpoint may initiate a key update), §6.4 and §6.5 (which receive
keys a packet uses).
-/

namespace Quic9002.Spec

/-- RFC 9001 §6.1: "An endpoint MUST NOT initiate a key update prior to having confirmed the
handshake" and "MUST NOT initiate a subsequent key update unless it has received an
acknowledgment for a packet that was sent protected with keys from the current key phase".
The acknowledgment condition binds only updates after the first. -/
def mayInitiateKeyUpdate (handshakeConfirmed firstUpdate ackedCurrentPhasePacket : Bool) : Bool :=
  handshakeConfirmed && (firstUpdate || ackedCurrentPhasePacket)

/-- Receive keys. -/
inductive ReadKeys where
  | previous
  | current
  | next
  deriving DecidableEq, Repr

/-- RFC 9001 §6.5: a packet in the current key phase uses the current keys; otherwise "a
recovered packet number that is lower than any packet number from the current key phase uses
the previous packet protection keys; a recovered packet number that is higher than any packet
number from the current key phase requires the use of the next packet protection keys".
`none` covers the rest: a Key Phase that differs from the current one with a packet number
that is neither below nor above every current-phase packet number (equal to one of them, or
between two). §6.5 does not determine the keys there. It is not by itself an error: §6.4
makes it a KEY_UPDATE_ERROR only when removing protection with the old keys succeeds and
newer keys protected a lower packet number. With no packet of the current phase yet, both
clauses hold vacuously and §6.5 does not determine the keys either (`none`): they are the
previous keys while this endpoint's own update awaits the peer, and the next keys when the
peer starts an update (§6.2). -/
def selectReadKeys (currentPhase phase : Bool) (currentPhasePns : List Nat) (pn : Nat) :
    Option ReadKeys :=
  if phase = currentPhase then some .current
  else if currentPhasePns.isEmpty then none
  else if currentPhasePns.all (fun q => decide (pn < q)) then some .previous
  else if currentPhasePns.all (fun q => decide (q < pn)) then some .next
  else none

end Quic9002.Spec
