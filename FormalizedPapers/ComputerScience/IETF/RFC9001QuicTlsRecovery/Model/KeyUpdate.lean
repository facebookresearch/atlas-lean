/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `quic/codec/QuicReadCodec.cpp`, `quic/api/QuicTransportFunctions.cpp` and `quic/client/handshake/ClientHandshake.cpp` from mvfst (https://github.com/meta/mvfst), commit `a53d98a904db82930a35cb0832313aec15e414e0`, distributed under the MIT License by Meta Platforms, Inc. and affiliates.

- `fizz/crypto/KeyDerivation.cpp` and `fizz/record/Types-inl.h` from Fizz (https://github.com/facebookincubator/fizz), commit `b5e2f12e37a62dd7982c00b921bf69753aafa1bb`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9001QuicTlsRecovery.Spec.KeyUpdate

/-!
# mvfst model: key update

Transcribed from mvfst `quic/codec/QuicReadCodec.cpp` (`oneRttReadCipherToUse`, the phase
update after decryption, `canInitiateKeyUpdate`, `advanceOneRttReadPhase`),
`quic/api/QuicTransportFunctions.cpp` (`maybeInitiateKeyUpdate`, the per-phase packet count
in `updateConnection`) and the client's key installation in
`quic/client/handshake/ClientHandshake.cpp`. Ciphers are
abstracted to their presence, and a received packet is modeled only once it has
authenticated with the cipher selected for it (a failed decryption changes no state); the
Key Phase bit is `KeyPhaseZero = false`, `KeyPhaseOne = true`.
-/

namespace Quic9002.Mvfst

/-- The 1-RTT receive state of `QuicReadCodec`. -/
structure ReadCodecState where
  /-- The Key Phase of the current read keys. -/
  currentOneRttReadPhase : Bool
  /-- The first packet number decrypted with the current read keys; `none` before one. -/
  currentOneRttReadPhaseStartPacketNum : Option Nat
  /-- Whether a previous-phase read cipher is installed. -/
  hasPreviousOneRttReadCipher : Bool
  /-- Whether a current-phase read cipher is installed. -/
  hasCurrentOneRttReadCipher : Bool
  /-- Whether a next-phase read cipher is installed. -/
  hasNextOneRttReadCipher : Bool
  deriving DecidableEq, Repr

/-- Which receive cipher a packet goes to. -/
inductive ReadCipher where
  | previous
  | current
  | next
  deriving DecidableEq, Repr

/-- `oneRttReadCipherToUse` in `tryParseShortHeaderPacket`; `none` is `CipherUnavailable`
(a missing cipher). -/
def oneRttReadCipherToUse (s : ReadCodecState) (keyPhase : Bool) (packetNum : Nat) :
    Option ReadCipher :=
  if keyPhase = s.currentOneRttReadPhase then
    (if s.hasCurrentOneRttReadCipher then some .current else none)
  else
    let usePrevious := match s.currentOneRttReadPhaseStartPacketNum with
      | none => true
      | some start => decide (packetNum < start)
    if usePrevious then (if s.hasPreviousOneRttReadCipher then some .previous else none)
    else if s.hasNextOneRttReadCipher then some .next else none

/-- State after a packet authenticates with `used`: a peer key update promotes next to
current (the old current becomes previous); the first packet decrypted with the current cipher
records the phase's start packet. -/
def afterDecrypt (s : ReadCodecState) (keyPhase : Bool) (packetNum : Nat) (used : ReadCipher) :
    ReadCodecState :=
  let s := if used = .next then
      { currentOneRttReadPhase := keyPhase, currentOneRttReadPhaseStartPacketNum := none,
        hasPreviousOneRttReadCipher := s.hasCurrentOneRttReadCipher,
        hasCurrentOneRttReadCipher := true, hasNextOneRttReadCipher := false }
    else s
  if s.currentOneRttReadPhaseStartPacketNum.isNone && !decide (used = .previous) then
    { s with currentOneRttReadPhaseStartPacketNum := some packetNum }
  else s

/-- `QuicReadCodec::canInitiateKeyUpdate`. -/
def canInitiateKeyUpdate (s : ReadCodecState) : Bool :=
  s.hasNextOneRttReadCipher && s.currentOneRttReadPhaseStartPacketNum.isSome

/-- `TransportSettings` fields read by `maybeInitiateKeyUpdate`. -/
structure KeyUpdateSettings where
  /-- Whether the endpoint initiates key updates. -/
  initiateKeyUpdate : Bool
  /-- The packet count that triggers the first update, if set. -/
  firstKeyUpdatePacketCount : Option Nat
  /-- The packet count that triggers an update otherwise. -/
  keyUpdatePacketCountInterval : Nat
  deriving DecidableEq, Repr

/-- Connection state for key update initiation. `handshakeConfirmed` is not read by mvfst's
guard; it is tracked so the RFC precondition can be evaluated on the same states. -/
structure ConnKeyState where
  /-- Whether the endpoint is a server. -/
  isServer : Bool
  /-- Whether the negotiated version is `QuicVersion::MVFST`. -/
  versionIsMvfst : Bool
  /-- The key update settings. -/
  settings : KeyUpdateSettings
  /-- 1-RTT packets sent in the current write phase. -/
  oneRttWritePacketsSentInCurrentPhase : Nat
  /-- The 1-RTT receive state. -/
  read : ReadCodecState
  /-- Whether the handshake is confirmed. -/
  handshakeConfirmed : Bool
  deriving DecidableEq, Repr

/-- The condition under which `maybeInitiateKeyUpdate` initiates a key update. -/
def initiatesKeyUpdate (c : ConnKeyState) : Bool :=
  c.settings.initiateKeyUpdate &&
    !(c.isServer && c.versionIsMvfst && c.settings.firstKeyUpdatePacketCount.isSome) &&
    decide (c.settings.firstKeyUpdatePacketCount.getD c.settings.keyUpdatePacketCountInterval <
      c.oneRttWritePacketsSentInCurrentPhase) &&
    canInitiateKeyUpdate c.read

/-- Client events that move the key update state. -/
inductive ClientEvent where
  /-- `ClientHandshake::computeCiphers(OneRttRead)` installs the current and the next read
  ciphers when the client derives 1-RTT keys, before the handshake is confirmed. -/
  | oneRttKeysDerived
  /-- A 1-RTT packet with this packet number and Key Phase arrives and authenticates with the
  cipher `oneRttReadCipherToUse` selects; with no cipher it is dropped. -/
  | recvOneRtt (packetNum : Nat) (keyPhase : Bool)
  /-- `updateConnection` counts a sent packet of the current write phase. -/
  | sendOneRtt
  /-- A HANDSHAKE_DONE frame: `handshakeConfirmed` (client side). -/
  | handshakeDone
  deriving DecidableEq, Repr

/-- One client event. -/
def clientStep (c : ConnKeyState) : ClientEvent → ConnKeyState
  | .oneRttKeysDerived =>
    { c with read := { c.read with hasCurrentOneRttReadCipher := true,
                                   hasNextOneRttReadCipher := true } }
  | .recvOneRtt pn phase =>
    match oneRttReadCipherToUse c.read phase pn with
    | some used => { c with read := afterDecrypt c.read phase pn used }
    | none => c
  | .sendOneRtt =>
    { c with oneRttWritePacketsSentInCurrentPhase := c.oneRttWritePacketsSentInCurrentPhase + 1 }
  | .handshakeDone => { c with handshakeConfirmed := true }

/-- `kFirstKeyUpdatePacketCount` (QuicConstants.h). -/
def kFirstKeyUpdatePacketCount : Nat := 500

/-- A client configured to initiate key updates with key update interval `interval`, before
the handshake: no 1-RTT keys yet. -/
def keyUpdatingClient (interval : Nat) : ConnKeyState where
  isServer := false
  versionIsMvfst := false
  settings := { initiateKeyUpdate := true, firstKeyUpdatePacketCount := some kFirstKeyUpdatePacketCount,
                keyUpdatePacketCountInterval := interval }
  oneRttWritePacketsSentInCurrentPhase := 0
  read := { currentOneRttReadPhase := false, currentOneRttReadPhaseStartPacketNum := none,
            hasPreviousOneRttReadCipher := false, hasCurrentOneRttReadCipher := false,
            hasNextOneRttReadCipher := false }
  handshakeConfirmed := false

end Quic9002.Mvfst
