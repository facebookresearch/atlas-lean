/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9846Tls13.Basic

/-! # RFC 9846 Appendix A handshake state machines

Appendix A.1 (client) and A.2 (server) as executable automata over handshake events, with the
prose constraints the diagrams leave implicit: at most one HelloRetryRequest (§4.2.4), early data
only with the first ClientHello and a PSK (§4.3.10), no CertificateRequest under a PSK (§4.4.2),
and no early_data response to an unoffered extension (§4.3). Transient states with no input
(RECVD_CH, NEGOTIATED, WAIT_FLIGHT2) are folded into the server's `negotiate` event; the
client's "Recv HelloRetryRequest; Send ClientHello" pair is one `helloRetryRequest` event.

The client automaton is a receive-side projection of A.1: its events are the ClientHello and the
messages it receives. The sends on A.1's WAIT_FINISHED → CONNECTED edge after the server
Finished ([EndOfEarlyData], [Certificate [+ CertificateVerify]], Finished) are not modeled; the
`finished` event stands for that whole edge, so CONNECTED is the state after the client's own
Finished, and the client state does not record whether a CertificateRequest arrived, since only
that flight depends on it. -/

set_option autoImplicit false

namespace Tls13.Spec

/-- Client states of Appendix A.1. -/
inductive ClientState where
  | start | waitSH | waitEE | waitCertCR | waitCert | waitCV | waitFinished | connected
  deriving DecidableEq, Repr

/-- Events of A.1: the client's ClientHello (offering 0-RTT, and so a PSK, or not) and each
message received. `serverHello psk` records whether a PSK was selected; `encryptedExtensions ea`
whether the server's EncryptedExtensions carried "early_data". `finished` is the server Finished
together with the rest of its A.1 edge, the client's final flight, which is not modeled. -/
inductive ClientMsg where
  | clientHello (zeroRtt : Bool) | helloRetryRequest | serverHello (psk : Bool)
  | encryptedExtensions (earlyAccepted : Bool) | certificateRequest | certificate
  | certificateVerify | finished
  deriving DecidableEq, Repr

/-- A.1 state plus the facts later transitions depend on. -/
structure Client where
  /-- The A.1 state. -/
  state : ClientState
  /-- A HelloRetryRequest was received; a second one is illegal (§4.2.4). -/
  retried : Bool
  /-- The ServerHello selected a PSK. -/
  psk : Bool
  /-- 0-RTT is in progress: offered in the first ClientHello, ended by a HelloRetryRequest or the
  server Finished. -/
  zeroRtt : Bool
  /-- The server's EncryptedExtensions carried "early_data", accepting 0-RTT. -/
  earlyAccepted : Bool
  deriving DecidableEq, Repr

/-- START, before the first ClientHello. -/
def Client.init : Client := ⟨.start, false, false, false, false⟩

/-- One A.1 transition, `none` for an illegal event. -/
def Client.step (c : Client) (m : ClientMsg) : Option Client :=
  match c.state, m with
  | .start, .clientHello z => some { c with state := .waitSH, zeroRtt := z }
  -- §4.2.4: a second HelloRetryRequest is fatal; §4.2.2, §4.3.10: no early data after it.
  | .waitSH, .helloRetryRequest =>
    if c.retried then none else some { c with retried := true, zeroRtt := false }
  | .waitSH, .serverHello p => some { c with state := .waitEE, psk := p }
  -- §4.3: "early_data" in EncryptedExtensions only answers an offered extension; §4.3.10,
  -- §4.3.11: accepting early data requires the selected PSK.
  | .waitEE, .encryptedExtensions ea =>
    if ea && !(c.zeroRtt && c.psk) then none
    else some { c with state := if c.psk then .waitFinished else .waitCertCR, earlyAccepted := ea }
  | .waitCertCR, .certificateRequest => some { c with state := .waitCert }
  | .waitCertCR, .certificate | .waitCert, .certificate => some { c with state := .waitCV }
  | .waitCV, .certificateVerify => some { c with state := .waitFinished }
  -- 0-RTT sending ends when the server Finished is received. The client's final flight on the
  -- same A.1 edge is not modeled; CONNECTED is the state after it.
  | .waitFinished, .finished => some { c with state := .connected, zeroRtt := false }
  | _, _ => none

/-- Run A.1 over a sequence of events. -/
def Client.run (c : Client) (ms : List ClientMsg) : Option Client := ms.foldlM Client.step c

/-- A.1 `K_recv`: plaintext before ServerHello, handshake keys until the server Finished,
then an application key. -/
def ClientState.recvKey (st : ClientState) (k : Key) : Bool :=
  match st with
  | .start | .waitSH => k == .plaintext
  | .connected => k.isApp
  | _ => k == .handshake

/-- A.1 margins and §4.5.3: application data goes under the early key between the first
ClientHello and the server Finished when 0-RTT was offered, and under an application key once
CONNECTED, which here is the state after the client's unmodeled final flight. Permissive after an
EncryptedExtensions that rejects early data. -/
def Client.maySendData (c : Client) (k : Key) : Bool :=
  (k == .early && c.zeroRtt && c.state != .start && c.state != .connected) ||
    (k.isApp && c.state == .connected)

/-- A.1 event sequences from WAIT_EE to CONNECTED. -/
def eeWords (p z : Bool) : List (List ClientMsg) :=
  ([false] ++ if z && p then [true] else []).flatMap fun ea =>
    if p then [[.encryptedExtensions ea, .finished]] else
      [[.encryptedExtensions ea, .certificate, .certificateVerify, .finished],
       [.encryptedExtensions ea, .certificateRequest, .certificate, .certificateVerify, .finished]]

/-- A.1 event sequences from WAIT_SH to CONNECTED. -/
def shWords (r z : Bool) : List (List ClientMsg) :=
  ([true, false].flatMap fun p => (eeWords p z).map (.serverHello p :: ·)) ++
    if r then [] else
      [true, false].flatMap fun p => (eeWords p false).map (.helloRetryRequest :: .serverHello p :: ·)

/-- Every A.1 event sequence from `c` that ends in CONNECTED (A.1 has no cycles). -/
def Client.completions : Client → List (List ClientMsg)
  | ⟨.connected, _, _, _, _⟩ => [[]]
  | ⟨.waitFinished, _, _, _, _⟩ => [[.finished]]
  | ⟨.waitCV, _, _, _, _⟩ => [[.certificateVerify, .finished]]
  | ⟨.waitCert, _, _, _, _⟩ => [[.certificate, .certificateVerify, .finished]]
  | ⟨.waitCertCR, _, _, _, _⟩ =>
    [[.certificate, .certificateVerify, .finished],
     [.certificateRequest, .certificate, .certificateVerify, .finished]]
  | ⟨.waitEE, _, p, z, _⟩ => eeWords p z
  | ⟨.waitSH, r, _, z, _⟩ => shWords r z
  | ⟨.start, r, _, _, _⟩ => [true, false].flatMap fun z => (shWords r z).map (.clientHello z :: ·)

/-- Error conditions of this slice, each with the alert RFC 9846 names for it. -/
inductive Violation where
  | finishedMismatch | badSignature | secondRetry | keyUpdateBeforeFinished | unsolicitedEarlyData
  | emptyServerCertificate | earlyDataWithoutPsk | invalidKeyUpdateRequest | decryptionFailed
  | noContentType
  deriving DecidableEq, Repr

/-- §4.5.3, §4.5.2, §4.2.4, §4.7.3, §4.3, §4.5.1.3; early data without the selected PSK
(§4.3.11, selected_identity 0, and §6) and a `request_update` other than 0 or 1 (§4.7.3) need
`illegal_parameter`; a failed AEAD decryption needs `bad_record_mac` (§5.2), and plaintext with
no content type `unexpected_message` (§5.4). -/
def Violation.alert : Violation → Alert
  | .finishedMismatch | .badSignature => .decryptError
  | .secondRetry | .keyUpdateBeforeFinished | .noContentType => .unexpectedMessage
  | .unsolicitedEarlyData => .unsupportedExtension
  | .emptyServerCertificate => .decodeError
  | .earlyDataWithoutPsk | .invalidKeyUpdateRequest => .illegalParameter
  | .decryptionFailed => .badRecordMac

/-- §6.2: terminating "with an X alert" means sending X if any alert is sent at all. -/
def alertConforms (v : Violation) (sent : Option Alert) : Bool := sent.all (· == v.alert)

/-- Every A.1 state with every flag combination, for exhaustive kernel checks. -/
private def Client.all : List Client :=
  [ClientState.start, .waitSH, .waitEE, .waitCertCR, .waitCert, .waitCV, .waitFinished,
    .connected].flatMap fun st => [true, false].flatMap fun r => [true, false].flatMap fun p =>
      [true, false].flatMap fun z => [true, false].map fun e => ⟨st, r, p, z, e⟩

/-- Every A.1 event. -/
private def ClientMsg.all : List ClientMsg :=
  [.clientHello true, .clientHello false, .helloRetryRequest, .serverHello true,
   .serverHello false, .encryptedExtensions true, .encryptedExtensions false,
   .certificateRequest, .certificate, .certificateVerify, .finished]

private theorem Client.mem_all (c : Client) : c ∈ Client.all := by
  rcases c with ⟨st, r, p, z, e⟩
  cases st <;> cases r <;> cases p <;> cases z <;> cases e <;> decide

private theorem ClientMsg.mem_all (m : ClientMsg) : m ∈ ClientMsg.all := by
  cases m <;> simp [ClientMsg.all]

/-- Each A.1 transition extends a completion of its target to one of its source. -/
private theorem Client.step_completion {c c' : Client} {m : ClientMsg} (h : c.step m = some c')
    {w : List ClientMsg} (hw : w ∈ c'.completions) : m :: w ∈ c.completions := by
  have key : Client.all.all (fun c => ClientMsg.all.all fun m =>
      match c.step m with
      | some c' => c'.completions.all fun w => decide (m :: w ∈ c.completions)
      | none => true) = true := by decide +kernel
  have hc := List.all_eq_true.mp (List.all_eq_true.mp key c c.mem_all) m m.mem_all
  rw [h] at hc
  simpa using List.all_eq_true.mp hc w hw

/-- Any A.1 run that ends in CONNECTED follows one of `c.completions`. -/
theorem Client.run_connected {c c' : Client} {ms : List ClientMsg} (h : c.run ms = some c')
    (hc : c'.state = .connected) : ms ∈ c.completions := by
  induction ms generalizing c with
  | nil =>
    simp only [run, List.foldlM, pure, Option.some.injEq] at h
    subst h; rcases c with ⟨st, r, p, z, e⟩; simp at hc; subst hc; simp [completions]
  | cons m ms ih =>
    simp only [run, List.foldlM_cons] at h
    cases hm : c.step m with
    | none => simp [hm] at h
    | some c₁ => simp only [hm, Option.bind_eq_bind, Option.bind_some] at h; exact step_completion hm (ih h)

/-- A.1 reaches CONNECTED from START exactly on `Client.init.completions` (closed form in
`Examples/Spec.lean`). These are receive-side sequences: the ClientHello and the messages
received, without the client's final flight. -/
theorem Client.connected_iff (ms : List ClientMsg) :
    (∃ c, Client.init.run ms = some c ∧ c.state = .connected) ↔ ms ∈ Client.init.completions := by
  refine ⟨fun ⟨_, h, hc⟩ => run_connected h hc, fun hm => ?_⟩
  have key : Client.init.completions.all
      (fun w => match Client.init.run w with | some c => c.state == .connected | none => false) =
      true := by decide +kernel
  have hw := List.all_eq_true.mp key ms hm
  split at hw
  · next c hc => exact ⟨c, hc, by simpa using hw⟩
  · simp at hw

/-- Server states of Appendix A.2 that wait for input. -/
inductive ServerState where
  | start | waitEOED | waitCert | waitCV | waitFinished | connected
  deriving DecidableEq, Repr

/-- Events of A.2. `helloRetry` is "Recv ClientHello; Send HelloRetryRequest"; `negotiate`
is "Recv ClientHello; select parameters; send ServerHello ... Finished" with the server's
choices of PSK, 0-RTT acceptance and certificate-based client authentication. -/
inductive ServerMsg where
  | helloRetry | negotiate (psk zeroRtt clientAuth : Bool) | endOfEarlyData
  | certificate (empty : Bool) | certificateVerify | finished
  deriving DecidableEq, Repr

/-- A.2 state plus the facts later transitions depend on. -/
structure Server where
  /-- The A.2 state. -/
  state : ServerState
  /-- A HelloRetryRequest was sent; the model allows one (§4.2.4) and then no 0-RTT (§4.3.10). -/
  retried : Bool
  /-- The server chose certificate-based client authentication. -/
  clientAuth : Bool
  deriving DecidableEq, Repr

/-- START, before any ClientHello. -/
def Server.init : Server := ⟨.start, false, false⟩

/-- One A.2 transition, `none` for an illegal event or choice. -/
def Server.step (s : Server) (m : ServerMsg) : Option Server :=
  match s.state, m with
  -- One HelloRetryRequest: A.2 has no limit, but a conforming client aborts on a second one
  -- (§4.2.4), so no handshake with two reaches CONNECTED.
  | .start, .helloRetry => if s.retried then none else some { s with retried := true }
  -- §4.3.10: 0-RTT needs the PSK and the first ClientHello; §4.4.2: no CertificateRequest with
  -- a resumption or an external PSK (the RFC 8773 certificate-with-PSK extension is out of scope).
  | .start, .negotiate p z a =>
    if (z && !(p && !s.retried)) || (a && p) then none
    else some { s with state := if z then .waitEOED else if a then .waitCert else .waitFinished,
                       clientAuth := a }
  | .waitEOED, .endOfEarlyData =>
    some { s with state := if s.clientAuth then .waitCert else .waitFinished }
  | .waitCert, .certificate e => some { s with state := if e then .waitFinished else .waitCV }
  | .waitCV, .certificateVerify => some { s with state := .waitFinished }
  | .waitFinished, .finished => some { s with state := .connected }
  | _, _ => none

/-- Run A.2 over a sequence of events. -/
def Server.run (s : Server) (ms : List ServerMsg) : Option Server := ms.foldlM Server.step s

/-- A.2 `K_recv`: plaintext before the server flight, early keys in WAIT_EOED, handshake keys
until the client Finished, then an application key. -/
def ServerState.recvKey (st : ServerState) (k : Key) : Bool :=
  match st with
  | .start => k == .plaintext
  | .waitEOED => k == .early
  | .connected => k.isApp
  | _ => k == .handshake

/-- A.2 "Can send app data after here": after the server Finished, under an application key. -/
def ServerState.maySendData (st : ServerState) (k : Key) : Bool :=
  k.isApp && st != .start

/-- Every A.2 event sequence from `s` that ends in CONNECTED. -/
def Server.completions : Server → List (List ServerMsg)
  | ⟨.connected, _, _⟩ => [[]]
  | ⟨.waitFinished, _, _⟩ => [[.finished]]
  | ⟨.waitCV, _, _⟩ => [[.certificateVerify, .finished]]
  | ⟨.waitCert, _, _⟩ => [[.certificate true, .finished], [.certificate false, .certificateVerify, .finished]]
  | ⟨.waitEOED, _, true⟩ =>
    [[.endOfEarlyData, .certificate true, .finished],
     [.endOfEarlyData, .certificate false, .certificateVerify, .finished]]
  | ⟨.waitEOED, _, false⟩ => [[.endOfEarlyData, .finished]]
  | ⟨.start, r, _⟩ =>
    let first : List (List ServerMsg) :=
      [[.negotiate false false false, .finished], [.negotiate true false false, .finished],
       [.negotiate false false true, .certificate true, .finished],
       [.negotiate false false true, .certificate false, .certificateVerify, .finished]] ++
      if r then [] else [[.negotiate true true false, .endOfEarlyData, .finished]]
    first ++ if r then [] else
      [[.negotiate false false false, .finished], [.negotiate true false false, .finished],
       [.negotiate false false true, .certificate true, .finished],
       [.negotiate false false true, .certificate false, .certificateVerify, .finished]].map
        (.helloRetry :: ·)

/-- Every A.2 state with every flag combination. -/
private def Server.all : List Server :=
  [ServerState.start, .waitEOED, .waitCert, .waitCV, .waitFinished, .connected].flatMap fun st =>
    [true, false].flatMap fun r => [true, false].map fun a => ⟨st, r, a⟩

/-- Every A.2 event. -/
private def ServerMsg.all : List ServerMsg :=
  [.helloRetry, .endOfEarlyData, .certificate true, .certificate false, .certificateVerify,
    .finished] ++ [true, false].flatMap fun p => [true, false].flatMap fun z =>
      [true, false].map fun a => .negotiate p z a

private theorem Server.mem_all (s : Server) : s ∈ Server.all := by
  rcases s with ⟨st, r, a⟩; cases st <;> cases r <;> cases a <;> decide

private theorem ServerMsg.mem_all (m : ServerMsg) : m ∈ ServerMsg.all := by
  cases m with
  | negotiate p z a => cases p <;> cases z <;> cases a <;> decide
  | certificate e => cases e <;> decide
  | _ => decide

/-- Each A.2 transition extends a completion of its target to one of its source. -/
private theorem Server.step_completion {s s' : Server} {m : ServerMsg} (h : s.step m = some s')
    {w : List ServerMsg} (hw : w ∈ s'.completions) : m :: w ∈ s.completions := by
  have key : Server.all.all (fun s => ServerMsg.all.all fun m =>
      match s.step m with
      | some s' => s'.completions.all fun w => decide (m :: w ∈ s.completions)
      | none => true) = true := by decide +kernel
  have hs := List.all_eq_true.mp (List.all_eq_true.mp key s s.mem_all) m m.mem_all
  rw [h] at hs
  simpa using List.all_eq_true.mp hs w hw

/-- Any A.2 run that ends in CONNECTED follows one of `s.completions`. -/
theorem Server.run_connected {s s' : Server} {ms : List ServerMsg} (h : s.run ms = some s')
    (hs : s'.state = .connected) : ms ∈ s.completions := by
  induction ms generalizing s with
  | nil =>
    simp only [run, List.foldlM, pure, Option.some.injEq] at h
    subst h; rcases s with ⟨st, r, a⟩; simp at hs; subst hs; simp [completions]
  | cons m ms ih =>
    simp only [run, List.foldlM_cons] at h
    cases hm : s.step m with
    | none => simp [hm] at h
    | some s₁ => simp only [hm, Option.bind_eq_bind, Option.bind_some] at h; exact step_completion hm (ih h)

/-- A.2 reaches CONNECTED from START exactly on `Server.init.completions`. -/
theorem Server.connected_iff (ms : List ServerMsg) :
    (∃ s, Server.init.run ms = some s ∧ s.state = .connected) ↔ ms ∈ Server.init.completions := by
  refine ⟨fun ⟨_, h, hs⟩ => run_connected h hs, fun hm => ?_⟩
  have key : Server.init.completions.all
      (fun w => match Server.init.run w with | some s => s.state == .connected | none => false) =
      true := by decide +kernel
  have hw := List.all_eq_true.mp key ms hm
  split at hw
  · next s hs => exact ⟨s, hs, by simpa using hw⟩
  · simp at hw

end Tls13.Spec
