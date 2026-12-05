/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5321Smtp.Bytes

/-!
# RFC 5321 command sequencing (§3.3, §3.8, §4.1.1, §4.1.4, §4.2.2, §4.3.2)

State: whether an EHLO or HELO was accepted, whether a mail transaction is
open, its recipient count, and whether the transmission channel was closed.
Buffer contents (reverse-path, forward-paths, mail data) are abstracted to the
open transaction and its count. `rfcAllows` lists every reply class and next
state the RFC permits, all of them where it leaves a choice (nested MAIL, DATA
without recipients, a refused DATA). It is one step from a state reachable from
`Sess.init`, the state after the server's 220 greeting: an open transaction
implies a greeting, and recipients imply a transaction.

* §4.1.1.1, §4.1.4: an accepted EHLO or HELO closes any transaction as RSET
  does; a refused one leaves the server "in the same state". The reset and
  failure-code rules name EHLO; a HELO inside a transaction may get 503.
* §4.1.4: mail transactions need a prior EHLO or HELO; a refused MAIL leaves the
  server in the same state. §3.3: RCPT without MAIL "MUST return a 503".
* §4.1.1.4: the end of data closes the transaction: its processing "consumes
  the information in the reverse-path buffer, the forward-path buffer, and the
  mail data buffer, and on the completion of this command these buffers are
  cleared", whether it succeeds or gets a failure reply. A DATA refused instead
  of 354 (§4.3.2 lists "E: 503, 554" beside "I: 354 -> data -> S: 250") never
  reaches that processing, so the transaction stays open; §4.1.4 likewise lets
  a client send a new MAIL only after the previous transaction "successfully
  concluded with a successful DATA command" or "was aborted, e.g., with a RSET
  or new EHLO". `data` is one step, so a refused DATA may leave the transaction
  open (refused instead of 354) or closed (refused after the end of data).
* §4.1.1.10: QUIT gets 221, aborts the transaction and closes the session; no
  command follows it. §4.1.1.5: "The receiver MUST send a "250 OK" reply to a
  RSET command with no arguments ... at any time."
* §4.1.4: NOOP and VRFY SHOULD work without EHLO, so 503 is permitted there.
  VRFY's verdict picks a 2yz or a refusal; exact codes are not modeled.
* §4.2.2 and §4.2.3 give 421 as "Service not available, closing transmission
  channel (This may be a reply to any command if the service knows it must
  shut down)", and §4.3.2 lists it among the codes "any SMTP command can
  return". §3.8 lets the server close the connection "After detecting the need
  to shut down the SMTP service and returning a 421 response code". So in an
  open session every command may get 421, whatever its verdict, and 421 closes
  the session as 221 does, aborting any transaction (`rfcAllows_shutdown_iff`).
  The rules above give the replies when the service is not shutting down, such
  as the 250 that RSET MUST get and QUIT's 221. A 421 sent "asynchronously from
  command receipt" reaches the client "after the next command is issued"
  (§3.8), as the reply to that command.

Only 221 and 421 close the session (`closed_iff_of_rfcAllows`). A modeled
command line is well formed and within the §4.5.3.1.4 limit, so 500 and 501,
which §4.3.2 also lets any command return, arise only as refusals of an
argument. Not modeled: the connection-opening reply ("a 554 response MAY be
given in the initial connection opening message instead of the 220", after
which the server "MUST still wait for the client to send a QUIT" and "SHOULD
respond to any intervening commands with "503 bad sequence of commands"",
§3.1), and the connection closing without a reply, on a timeout (§3.8,
§4.5.3.2) or a network failure (§4.1.1.10), which answers no command.

`data` is the DATA command with its mail data and end-of-data indication (the
octets: `Smtp.Spec.rfcData`). EXPN, HELP and arguments other than MAIL and
RCPT paths are not modeled.
-/

namespace Smtp.Spec

/-- The commands whose sequencing is modeled (§4.1.1). -/
inductive Verb where
  | helo | ehlo | mail | rcpt | data | rset | noop | quit | vrfy
  deriving DecidableEq, Repr

/-- The server's verdict on the command's argument, or for `data` on the
message. Ignored by commands that have none. -/
inductive Verdict where
  | ok | refuse
  deriving DecidableEq, Repr

/-- Reply classes. Exact codes inside a class (250 versus 252, 501 versus 550)
are not distinguished. -/
inductive Reply where
  /-- A 2yz completion other than 221. -/
  | ok
  /-- 503, "Bad sequence of commands". -/
  | badSequence
  /-- Any other 4yz or 5yz: a negative reply other than 503 and 421. -/
  | refused
  /-- 221, "Service closing transmission channel": the reply to QUIT. -/
  | closing
  /-- 421, "Service not available, closing transmission channel (This may be a
  reply to any command if the service knows it must shut down)" (§4.2.2). -/
  | shutdown
  deriving DecidableEq, Repr

/-- The session state the sequencing rules depend on. -/
structure Sess where
  /-- An EHLO or HELO was accepted. -/
  greeted : Bool
  /-- A mail transaction is open. -/
  inTx : Bool
  /-- Recipients accepted in the open transaction. -/
  rcpts : Nat
  /-- The transmission channel was closed: QUIT got 221, or a command got 421. -/
  closed : Bool
  deriving DecidableEq, Repr

/-- The state when the session opens, after the server's 220 greeting. -/
def Sess.init : Sess := ⟨false, false, 0, false⟩

/-- The state once 221 (§4.1.1.10) or 421 (§3.8) closed the transmission
channel: any transaction is aborted and no command follows. -/
def Sess.done : Sess := ⟨false, false, 0, true⟩

/-- Close the mail transaction and forget its recipients (RSET, end of data). -/
def Sess.clearTx (s : Sess) : Sess := { s with inTx := false, rcpts := 0 }

/-- Replies and next states RFC 5321 permits. -/
def rfcAllows (s : Sess) (v : Verb) (d : Verdict) (r : Reply) (s' : Sess) : Bool :=
  if s.closed then false else
  -- §4.2.2, §4.2.3: 421 "may be a reply to any command if the service knows it must shut down";
  -- §3.8 then lets the server close the connection.
  if r == .shutdown then s' == Sess.done else
  match v with
  | .helo =>
    (s.inTx && r == .badSequence && s' == s) ||
      (match d with
        | .ok => r == .ok && s' == ⟨true, false, 0, false⟩
        | .refuse => r == .refused && s' == s)
  | .ehlo =>
    match d with
    | .ok => r == .ok && s' == ⟨true, false, 0, false⟩
    | .refuse => r == .refused && s' == s
  | .mail =>
    if !s.greeted then r == .badSequence && s' == s
    else match d with
      | .ok => (r == .ok && s' == ⟨true, true, 0, false⟩) || (s.inTx && r == .badSequence && s' == s)
      | .refuse => (r == .refused || (s.inTx && r == .badSequence)) && s' == s
  | .rcpt =>
    if !s.inTx then r == .badSequence && s' == s
    else match d with
      | .ok => r == .ok && s' == { s with rcpts := s.rcpts + 1 }
      | .refuse => r == .refused && s' == s
  | .data =>
    if !s.inTx || decide (s.rcpts = 0) then (r == .badSequence || r == .refused) && s' == s
    else match d with
      | .ok => r == .ok && s' == s.clearTx
      -- A refusal after the end of data closes the transaction (§4.1.1.4); one sent instead of 354
      -- (§4.3.2) leaves it open (§4.1.4).
      | .refuse => r == .refused && (s' == s.clearTx || s' == s)
  | .rset => r == .ok && s' == s.clearTx
  -- §4.1.1.9: NOOP gets 250 and changes nothing. Before EHLO, §4.1.4 says servers SHOULD (not MUST)
  -- "process these normally (that is, not return a 503 code)", so 503 there is allowed but
  -- discouraged.
  | .noop => s' == s && (r == .ok || (!s.greeted && r == .badSequence))
  | .vrfy =>
    s' == s && ((!s.greeted && r == .badSequence) ||
      (match d with
        | .ok => r == .ok
        | .refuse => r == .refused))
  | .quit => r == .closing && s' == Sess.done

/-- No command follows a closed session. -/
theorem rfcAllows_of_closed {s : Sess} (h : s.closed = true) (v : Verb) (d : Verdict) (r : Reply)
    (s' : Sess) : rfcAllows s v d r s' = false := by
  simp [rfcAllows, h]

/-- §4.2.2, §4.2.3, §3.8: in an open session every command may get 421, whatever
its verdict, and 421 always closes the session. -/
theorem rfcAllows_shutdown_iff {s : Sess} (h : s.closed = false) (v : Verb) (d : Verdict)
    (s' : Sess) : rfcAllows s v d .shutdown s' = true ↔ s' = Sess.done := by
  simp [rfcAllows, h]

/-- §4.1.1.10: 221 answers QUIT, and only QUIT, and closes the session. -/
theorem rfcAllows_closing_iff (s : Sess) (v : Verb) (d : Verdict) (s' : Sess) :
    rfcAllows s v d .closing s' = true ↔ s.closed = false ∧ v = .quit ∧ s' = Sess.done := by
  cases v <;> cases d <;> simp [rfcAllows]

/-- §3.8: a permitted step closes the session exactly when its reply is 221 or 421. -/
theorem closed_iff_of_rfcAllows {s s' : Sess} {v : Verb} {d : Verdict} {r : Reply}
    (h : rfcAllows s v d r s' = true) : s'.closed = true ↔ r = .closing ∨ r = .shutdown := by
  obtain ⟨g, t, n, c⟩ := s
  cases c
  · cases r <;> cases v <;> cases d <;> simp [rfcAllows] at h <;> (try split at h) <;>
      simp_all [Sess.clearTx, Sess.done] <;> rcases h with rfl | rfl <;> rfl
  · simp [rfcAllows] at h

end Smtp.Spec
